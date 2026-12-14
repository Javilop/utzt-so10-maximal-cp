"""Figura de perfiles, v2 (Claude, 14 dic 2026). Uso: python perfil_plot_v2.py RESULTADOS.jsonl SALIDA.pdf

Lee las filas del perfil completo 4bb228ec (resultados.jsonl, huella comprobada) y clasifica cada vector ACEPTADO por sus
coordenadas, sea cual sea el dominio en que se busco:
  - caja del programa: limites globales del codigo, cerrados (A_u, A_d, phi_1, phi_2 en [-pi, pi], phi_d, c_nu, m_L, m_R);
  - tabla I: intervalos abiertos de la tabla I del articulo;
con los cortes comunes eta_e = -1, xi_d = -1 y |c_e| < 100. Para cada nodo (delta cada 5 grados, m_bb cada 0,025 meV) y cada
dominio toma el vector de menor chi^2 del programa y conserva su chi^2 lateral y su id. Cada valor es una cota superior del
minimo en la ventana del nodo, no un certificado; los nodos sin punto o con chi^2 >= 4 no son cotas inferiores. Las rachas se
cuentan por nodos, sin interpolar. Los segmentos entre marcadores solo guian la vista.
Imprime un JSON con, por dominio, los nodos (chi^2 del programa, chi^2 lateral, id), las rachas con chi^2 < 4 y la huella del PDF.
"""
import hashlib
import json
import math
import os
import signal
import sys
import tempfile
from pathlib import Path

DATA_SHA = '88c387b832b74fd1ff74c8bc16431821b302500226efe8d8ec71499ed975b111'
FASE = [float(g) for g in range(0, 360, 5)]
MBB = [round(0.60 + 0.025 * k, 3) for k in range(41)]
PI = math.pi
CAJA_PROGRAMA = [(0.08, 0.58), (0.0008, 0.012), (-PI, PI), (-PI, PI), (0.0002, PI), (0.01, 15.0), (12.0, 35.0), (0.4, 1.7)]
YT, YB = 0.428, 0.0057
VENTANA = {'fase': 0.1, 'mbb': 0.0005}


def exigir(ok, msg):
    if not ok:
        raise ValueError(msg)


def en_programa(p):
    return all(lo <= v <= hi for v, (lo, hi) in zip(p[:8], CAJA_PROGRAMA))


def en_tabla_I(p):
    au, ad, p1, p2, pd, cv, ml, mr = p[:8]
    return 0 < au < YT and 0 < ad < YB and -PI <= p1 <= PI and -PI <= p2 <= PI and 0 < pd < PI and 0.01 < cv < 15 \
        and 0.1 < ml < 100 and 0.1 < mr < 100


def principal():
    exigir(len(sys.argv) == 3, 'uso: RESULTADOS.jsonl SALIDA.pdf')
    src, dest = Path(sys.argv[1]), Path(sys.argv[2])
    raw = src.read_bytes()
    exigir(hashlib.sha256(raw).hexdigest() == DATA_SHA, 'huella de resultados.jsonl')
    exigir(dest.suffix == '.pdf' and not dest.exists(), 'destino')
    filas = [json.loads(l) for l in raw.decode('utf-8').splitlines()]
    nodos = {('fase', b): [] for b in FASE}
    nodos.update({('mbb', b): [] for b in MBB})
    usadas = 0
    for r in filas:
        if not (r['aceptado'] and abs(r['ce']) < 100 and r['p'][10] == -1 and r['p'][11] == -1):
            continue
        exigir(abs(r['distancia']) <= VENTANA[r['tipo']], f"ventana de {r['id']}")
        clave = (r['tipo'], r['blanco'])
        exigir(clave in nodos, f"blanco desconocido {clave}")
        nodos[clave].append(r)
        usadas += 1
    res = {}
    for dom, test in (('programa', en_programa), ('tabla_I', en_tabla_I)):
        res[dom] = {}
        for tipo, malla in (('fase', FASE), ('mbb', MBB)):
            serie = []
            for b in malla:
                cand = [r for r in nodos[(tipo, b)] if test(r['p'])]
                m = min(cand, key=lambda r: r['chi']) if cand else None
                serie.append(dict(blanco=b, chi=m['chi'] if m else None, chi_lateral=m['chi_articulo'] if m else None,
                                  id=m['id'] if m else None, candidatos=len(cand)))
            rachas, ini, prev = [], None, None
            for e in serie:
                if e['chi'] is not None and e['chi'] < 4:
                    ini = e['blanco'] if ini is None else ini
                    prev = e['blanco']
                elif ini is not None:
                    rachas.append([ini, prev])
                    ini = None
            if ini is not None:
                rachas.append([ini, prev])
            res[dom][tipo] = dict(nodos=serie, rachas_chi_menor_4=rachas,
                                  nodos_chi_menor_4=sum(1 for e in serie if e['chi'] is not None and e['chi'] < 4),
                                  nodos_ambos_menor_4=sum(1 for e in serie if e['chi'] is not None and e['chi'] < 4 and e['chi_lateral'] < 4),
                                  nodos_sin_punto=[e['blanco'] for e in serie if e['chi'] is None])
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    blue, orange, ink = '#005b8f', '#b53e0b', '#1a2636'
    plt.rcParams.update({'font.family': 'STIXGeneral', 'mathtext.fontset': 'stix', 'font.size': 10, 'pdf.fonttype': 42,
                         'axes.linewidth': .6, 'axes.edgecolor': ink, 'text.color': ink, 'axes.labelcolor': ink,
                         'xtick.color': ink, 'ytick.color': ink})
    fig, (a1, a2) = plt.subplots(2, 1, figsize=(6.55, 5.6))
    fig.subplots_adjust(left=.085, right=.974, bottom=.085, top=.93, hspace=.42)
    for ax, tipo, xlab, lim, ticks, bandas in (
            (a1, 'fase', r'$\delta_\ell$ (degrees)', (0, 360), list(range(0, 361, 45)), ((54, 80), (142, 218))),
            (a2, 'mbb', r'$m_{\beta\beta}$ (meV)', (0.6, 1.6), [0.6, 0.8, 1.0, 1.2, 1.4, 1.6], ((0.84, 0.87), (1.16, 1.29)))):
        ax.spines[['top', 'right']].set_visible(False)
        ax.tick_params(direction='out', length=3, width=.6, pad=3)
        ax.set(xlim=lim, ylim=(0, 12), xticks=ticks, yticks=range(0, 13, 2), xlabel=xlab, ylabel=r'$\chi^2$ (code inputs)')
        ax.set_axisbelow(True)
        ax.grid(axis='y', color='#d8dfe6', linewidth=.45)
        ax.axhline(4, ls=(0, (4, 3)), color=ink, lw=.85, zorder=2)
        for a, b in bandas:
            ax.plot([a, b], [4, 4], lw=3.0, color=ink, solid_capstyle='butt', zorder=3)
        for dom, col, mk, ls, z in (('tabla_I', orange, 's', (0, (2, 2)), 4), ('programa', blue, 'o', '-', 5)):
            x = [e['blanco'] for e in res[dom][tipo]['nodos']]
            y = [e['chi'] if e['chi'] is not None else float('nan') for e in res[dom][tipo]['nodos']]
            ax.plot(x, y, color=col, lw=.6, ls=ls, alpha=.55, zorder=z)
            ax.plot(x, y, color=col, lw=0, marker=mk, ms=3.6 if mk == 'o' else 3.3, mfc=col if mk == 'o' else 'white',
                    mec=col, mew=.8, zorder=z + .5, label='Code box' if dom == 'programa' else 'Table I box')
    a1.plot([], [], lw=3.0, color=ink, label=r'Reported $\chi^2<4$')
    a1.legend(ncol=3, loc='lower center', bbox_to_anchor=(.5, 1.02), frameon=False, handlelength=1.8, columnspacing=1.4,
              borderaxespad=0)
    with dest.open('xb') as f:
        fig.savefig(f, format='pdf', metadata={'Title': 'Window upper bounds on the nine-input statistic', 'CreationDate': None,
                                               'ModDate': None})
    plt.close(fig)
    out = dict(control=True, datos=DATA_SHA, filas=len(filas), filas_usadas=usadas,
               vectores_distintos_usados=len({tuple(r['p']) for v in nodos.values() for r in v}),
               pdf=dest.name, sha256=hashlib.sha256(dest.read_bytes()).hexdigest(), matplotlib=matplotlib.__version__, dominios=res)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    signal.alarm(180)
    with tempfile.TemporaryDirectory() as cache:
        os.environ.setdefault('MPLCONFIGDIR', cache)
        principal()
