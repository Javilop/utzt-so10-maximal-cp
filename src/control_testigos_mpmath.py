#!/usr/bin/env python3
"""Validacion independiente, a 120 cifras con mpmath, de testigos del perfil de fase y m_bb (Claude, 14 dic 2026).

Reutiliza, tras comprobar su SHA-256, las funciones del control ya revisado y ejecutado
control_independiente_A_B_mpmath.py (cab4729d): textura, fases, cubica con todas las ramas, proyectores, invariantes y chi^2.
Anade m_bb = |e^dagger M e^*| (e: autovector del electron, sacado de su proyector) y m_1. No usa el programa de los autores.
Lee una salida resultados.jsonl del perfil, comprueba su huella y valida los registros pedidos por su id.
Uso: python control_testigos_mpmath.py RESULTADOS.jsonl SHA256 ID [ID ...]
JSON por stdout, progreso por stderr. Tope interno de 120 s.
"""
import hashlib
import importlib.util
import json
import signal
import sys
import time
from pathlib import Path

from mpmath import mp

T0 = time.monotonic()
HERE = Path(__file__).resolve().parent
BASE = HERE / 'control_independiente_A_B_mpmath.py'
BASE_SHA = 'cab4729dcc217f63d140eda600357b41c28eea42022dea24a92bfa42625a9b89'
DPS = 120


def log(msg):
    print(f'[{time.monotonic() - T0:6.1f} s] {msg}', file=sys.stderr, flush=True)


def exigir(ok, msg):
    if not ok:
        raise ValueError(msg)


def cargar_base():
    src = BASE.read_bytes()
    exigir(hashlib.sha256(src).hexdigest() == BASE_SHA, 'huella del control base')
    spec = importlib.util.spec_from_file_location('control_base', BASE)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def masas(b, par, sg, zeta_e, b0, signo_ce):
    """Misma reconstruccion que calcular() del control base; devuelve m_bb, m_1, c_e y b."""
    yu, yd = b.quarks(par, sg)
    ell = b.cargados(sg['eta_e'], zeta_e)
    rama = min(b.ramas_cargadas(yu, yd, ell), key=lambda x: abs(x['b'] - b0))
    bb = rama['b']
    exigir(rama['ce2'] >= 0, 'c_e^2 negativo')
    r1, r2 = -rama['a'] / (bb - 1), 1 + 4 / (bb - 1)
    ce = signo_ce * mp.sqrt(rama['ce2'])
    u, d, w = b.parte(yu, mp.re), b.parte(yd, mp.re), b.parte(yd, mp.im)
    f_m = (u - d * (1 / r1)) * (1 / (r2 - 1))
    h_m = u - f_m * r2
    g_m = w * (1 / r1)
    i = mp.mpc(0, 1)
    ye = (h_m - f_m * 3 + g_m * (i * ce)) * r1
    yn = h_m - f_m * (3 * r2) + g_m * (i * par['cn'])
    mnu = f_m * par['ml'] - yn * mp.inverse(f_m) * yn.T * par['mr']
    _, q_e, _ = b.espectro(ye * ye.H)
    lam_n, _, _ = b.espectro(mnu * mnu.H)
    q = q_e[0]
    j = max(range(3), key=lambda k: abs(q[k, k]))
    nv = mp.sqrt(sum(abs(q[k, j]) ** 2 for k in range(3)))
    e = [q[k, j] / nv for k in range(3)]
    mbb = abs(sum(mp.conj(e[k]) * mnu[k, l] * mp.conj(e[l]) for k in range(3) for l in range(3)))
    return dict(mbb_meV=1000 * mbb, m1_meV=1000 * mp.sqrt(lam_n[0]), ce=ce, b=bb)


def rel(x, y):
    y = mp.mpf(y)
    return abs(x - y) / max(abs(y), mp.mpf('1e-300'))


def validar(b, r):
    a = r['testigo']
    par, sg, signo_ce, b0 = b.parametros(a)
    ramas = b.todas_las_ramas(par, sg)
    eleg = [x for x in ramas if x['admisible'] and x['ce'] * signo_ce > 0]
    exigir(len(eleg) > 0, 'sin rama elegible')
    sel = min(eleg, key=lambda x: abs(x['b'] - b0))
    exigir(abs(sel['b'] - b0) < mp.mpf('1e-8'), 'la rama del testigo no aparece')
    zeta_e = sel['zeta_e']
    minimo = min(x['chi_programa'] for x in ramas if x['admisible'])
    e = b.evaluar(par, sg, zeta_e, b0, signo_ce)
    m = masas(b, par, sg, zeta_e, b0, signo_ce)
    obs_mp = [mp.degrees(e['obs'][k]) for k in ('q12', 'q13', 'q23', 'dq')] + [e['obs'][k] for k in ('s12', 's13', 's23', 'd21', 'd31')]
    dd = abs((e['delta_grados'] - mp.mpf(r['delta']) + 180) % 360 - 180)
    dev = dict(chi_programa=rel(e['chi']['programa'], r['chi']), chi_lateral=rel(e['chi']['articulo'], r['chi_articulo']),
               delta_grados_abs=dd, mbb=rel(m['mbb_meV'], r['mbb_meV']), m1=rel(m['m1_meV'], r['m1_meV']),
               ce=rel(m['ce'], r['ce']), obs=max(rel(x, y) for x, y in zip(obs_mp, r['obs'])))
    pasa = all(v <= mp.mpf('1e-8') for k, v in dev.items() if k != 'delta_grados_abs') and dd <= mp.mpf('1e-8')
    pasa = pasa and int(zeta_e) == int(r['zeta_e']) and all(v < mp.mpf('1e-90') for k, v in e['ctrl'].items()
                                                            if k in ('reconstruye_Yd', 'reconstruye_Yu_con_r3', 'autovalores_con_signo_Ye'))
    t1 = dict(ru=0 < float(a['ru']) < 1, rd=0 < float(a['rd']) < 1, cn=0.01 < float(a['cn']) < 15, ml=0.1 < float(a['ml']) < 100,
              mr=0.1 < float(a['mr']) < 100)
    return dict(id=r['id'], tipo=r['tipo'], blanco=r['blanco'], dominio=r['dominio'], pasa=bool(pasa),
                recalculado=dict(chi_programa=mp.nstr(e['chi']['programa'], 15), chi_lateral=mp.nstr(e['chi']['articulo'], 15),
                                 delta_grados=mp.nstr(e['delta_grados'], 15), mbb_meV=mp.nstr(m['mbb_meV'], 15),
                                 m1_meV=mp.nstr(m['m1_meV'], 15), ce=mp.nstr(m['ce'], 15), zeta_e=int(zeta_e), b=mp.nstr(m['b'], 15),
                                 J=mp.nstr(e['lep']['J'], 12), X=mp.nstr(e['lep']['X'], 12)),
                registrado=dict(chi_programa=r['chi'], chi_lateral=r['chi_articulo'], delta_grados=r['delta'], mbb_meV=r['mbb_meV'],
                                m1_meV=r['m1_meV'], ce=r['ce']),
                desviaciones={k: mp.nstr(v, 3) for k, v in dev.items()},
                controles={k: mp.nstr(v, 3) for k, v in e['ctrl'].items()},
                rama_de_menor_chi=bool(sel['chi_programa'] == minimo), ramas_admisibles=sum(1 for x in ramas if x['admisible']),
                dentro_tabla_I_abierta=t1, abs_ce_menor_100=bool(abs(m['ce']) < 100))


def principal():
    mp.dps = DPS
    salida = dict(programa='control_testigos_mpmath.py', dps=DPS, terminado=False)
    try:
        exigir(len(sys.argv) >= 4, 'uso: RESULTADOS.jsonl SHA256 ID [ID ...]')
        ruta, huella, ids = Path(sys.argv[1]), sys.argv[2], sys.argv[3:]
        datos = ruta.read_bytes()
        exigir(hashlib.sha256(datos).hexdigest() == huella, 'huella de resultados.jsonl')
        regs = {}
        for linea in datos.decode('utf-8').splitlines():
            r = json.loads(linea)
            regs.setdefault(r['id'], r)
        b = cargar_base()
        salida['resultados'] = str(ruta)
        salida['testigos'] = []
        for i in ids:
            exigir(i in regs, f'no existe el id {i}')
            log(f'validando {i}')
            salida['testigos'].append(validar(b, regs[i]))
        salida['todos_pasan'] = all(t['pasa'] for t in salida['testigos'])
        salida['terminado'] = True
    except Exception:
        import traceback
        salida['error'] = traceback.format_exc()
    salida['segundos'] = round(time.monotonic() - T0, 2)
    print(json.dumps(salida, indent=1, ensure_ascii=False))


def _tope(signum, frame):
    raise TimeoutError('tope de 120 s')


if __name__ == '__main__':
    signal.signal(signal.SIGALRM, _tope)
    signal.alarm(120)
    principal()
