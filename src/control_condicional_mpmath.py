#!/usr/bin/env python3
"""Contraste independiente (Claude, 14 dic 2026), a 120 cifras con mpmath, de la prueba condicional de Astra
(conditional_v2.py 3124ca64: ocho valores centrales impresos fijados exactamente) y del nuevo minimo mixto de la
resiembra (c8acb855, results.control.best).

Ruta distinta de la de Astra: reconstruccion directa de Y_u, Y_d, Y_e y M_nu con el control base ya revisado y ejecutado
control_independiente_A_B_mpmath.py (cab4729d): textura, fases, cubica en b con todas sus ramas, proyectores espectrales e
invariantes de mezcla; m_bb y m_1 con control_testigos_mpmath.py (b70ed90b). No usa los diez momentos, ni certificate.py,
ni rank_check.py, ni conditional*.py, ni el programa de los autores.

Se toman los puntos medios de las ocho entradas libres y se resuelven de nuevo b y c_e.
El cotejo numerico no sustituye al certificado por intervalos. Se comprueba lo siguiente.
  - los ocho residuos frente a los centrales impresos (13.028, .2408, 2.783, 69.16 grados; .3036; .02249; 7.388e-5; 2.509e-3);
  - que la raiz cargada recalculada (b, c_e, zeta_e) coincide con la de la caja y es una de las ramas admisibles listadas;
  - s23^2, chi^2 lateral (solo s23), delta, m_bb, m_1, J, r1, r2, r3 frente a los intervalos impresos;
  - la caja del codigo publico (cerrada) recalculada, y el chi^2 con las constantes del codigo.
Para el vector mixto: phi_d -> t (inversa exacta de phi_d = (alpha - arg z) mod pi, comprobada a la vuelta) y chi^2 del
codigo, chi^2 lateral, delta, m_bb, b y c_e frente a los registrados.

Uso: python control_condicional_mpmath.py SALIDA_CONDICIONAL.json SHA256 RESIEMBRA_RESULTADO.json
JSON por stdout; progreso por stderr. Tope interno de 120 s.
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
MODULOS = {'base': ('control_independiente_A_B_mpmath.py', 'cab4729dcc217f63d140eda600357b41c28eea42022dea24a92bfa42625a9b89'),
           'ct': ('control_testigos_mpmath.py', 'b70ed90b74ce5682e8bb1c6c603bcf0628361781aec2596975492dc9a8d28612')}
RESIEMBRA_SHA = 'c8acb85547792cc25d56d99b941a883748c6e9309dc209de404df2359c0aba7c'
DPS = 120
NOMBRES = ('ru', 'rd', 'alpha', 'beta', 'b', 'ce', 't', 'cn', 'ml', 'mr')
CENTRALES = (('q12', '13.028'), ('q13', '0.2408'), ('q23', '2.783'), ('dq', '69.16'), ('s12', '0.3036'), ('s13', '0.02249'),
             ('d21', '7.388e-5'), ('d31', '2.509e-3'))
TOL_RESIDUO = '1e-20'     # relativo; las cajas tienen radio 1e-30
TOL_PRED = '0'  # sin ampliar el intervalo impreso al contrastar la reconstruccion numerica


def log(msg):
    print(f'[{time.monotonic() - T0:6.1f} s] {msg}', file=sys.stderr, flush=True)


def exigir(ok, msg):
    if not ok:
        raise ValueError(msg)


def cargar(nombre):
    fichero, huella = MODULOS[nombre]
    ruta = HERE / fichero
    exigir(hashlib.sha256(ruta.read_bytes()).hexdigest() == huella, f'huella de {fichero}')
    spec = importlib.util.spec_from_file_location('mod_' + nombre, ruta)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def intervalo(par):
    lo, hi = mp.mpf(par[0]), mp.mpf(par[1])
    exigir(lo <= hi, 'intervalo invertido')
    return lo, hi


def dentro(x, iv, tol):
    lo, hi = iv
    holgura = mp.mpf(tol) * max(abs(lo), abs(hi), mp.mpf(1))
    return bool(lo - holgura <= x <= hi + holgura)


def caja_codigo(b, par, sg, ce):
    """Caja global del programa publico (cerrada), con phi_d = (alpha - arg z) mod pi en la convencion del codigo."""
    y_u, y_d = [mp.mpf(x) for x in b.Y_U], [mp.mpf(x) for x in b.Y_D]
    u = mp.sqrt(y_u[0] * y_u[1] * y_u[2] / par['au'])
    d = sg['zeta_d'] * mp.sqrt(y_d[0] * y_d[1] * y_d[2] / par['ad'])
    z = u - par['t'] * d * mp.expj(par['phi1'])
    phid = (par['phi1'] - mp.arg(z)) % mp.pi
    f1, f2 = [mp.mpf(x) - 2 * mp.pi * mp.nint(mp.mpf(x) / (2 * mp.pi)) for x in (par['phi1'], par['phi2'])]
    ok = (mp.mpf('0.08') <= par['au'] <= mp.mpf('0.58') and mp.mpf('0.0008') <= par['ad'] <= mp.mpf('0.012')
          and -mp.pi <= f1 <= mp.pi and -mp.pi <= f2 <= mp.pi and mp.mpf('0.0002') <= phid <= mp.pi
          and mp.mpf('0.01') <= par['cn'] <= 15 and 12 <= par['ml'] <= 35 and mp.mpf('0.4') <= par['mr'] <= mp.mpf('1.7')
          and abs(ce) < 100)
    return bool(ok), phid


def caso_condicional(b, ct, res):
    caja = {k: intervalo(res['box'][k]) for k in NOMBRES}
    m = {k: (lo + hi) / 2 for k, (lo, hi) in caja.items()}
    ancho = max(hi - lo for lo, hi in caja.values())
    par = dict(au=m['ru'] * mp.mpf(b.Y_U[2]), ad=m['rd'] * mp.mpf(b.Y_D[2]), phi1=m['alpha'], phi2=m['beta'], t=m['t'],
               cn=m['cn'], ml=m['ml'], mr=m['mr'])
    sg = dict(eta_u=1, eta_d=1, zeta_d=1, eta_e=-1)     # convencion de conditional: xi_d = zeta_e = +1 tras invertir t
    signo_ce = 1 if m['ce'] > 0 else -1
    ramas = b.todas_las_ramas(par, sg)
    adm = [x for x in ramas if x['admisible']]
    sel = min((x for x in adm if x['ce'] * signo_ce > 0), key=lambda x: abs(x['b'] - m['b']))
    zeta_e = sel['zeta_e']
    e = b.evaluar(par, sg, zeta_e, m['b'], signo_ce)
    ms = ct.masas(b, par, sg, zeta_e, m['b'], signo_ce)
    res_rel = {}
    for k, c in CENTRALES:
        x = mp.degrees(e['obs'][k]) if k in ('q12', 'q13', 'q23', 'dq') else e['obs'][k]
        res_rel[k] = abs(x - mp.mpf(c)) / mp.mpf(c)
    pred = res['prediction']
    rec = dict(s23=e['obs']['s23'], chi_sided=e['chi']['articulo'], delta_deg=e['delta_grados'], mbb_meV=ms['mbb_meV'],
               m1_meV=ms['m1_meV'], J=e['lep']['J'], r1=e['r1'], r2=e['r2'], r3=e['r3'])
    contiene = {k: dentro(v, intervalo(pred[k]), TOL_PRED) for k, v in rec.items()}
    en_caja = all(dentro(v, caja[k], TOL_PRED) for k, v in (('b', e['b']), ('ce', e['ce'])))
    codigo, phid = caja_codigo(b, par, sg, e['ce'])
    pasa = (max(res_rel.values()) < mp.mpf(TOL_RESIDUO) and all(contiene.values()) and en_caja and zeta_e == 1
            and all(v < mp.mpf('1e-90') for k, v in e['ctrl'].items() if k in ('reconstruye_Yd', 'reconstruye_Yu_con_r3',
                                                                               'autovalores_con_signo_Ye'))
            and (codigo or not pred['code_interior']))
    return dict(id=res['id'], pasa=bool(pasa), ancho_max_caja=mp.nstr(ancho, 3),
                residuos_relativos={k: mp.nstr(v, 3) for k, v in res_rel.items()},
                recalculado={k: mp.nstr(v, 20) for k, v in rec.items()}, contenido_en_intervalos=contiene,
                raiz=dict(zeta_e=int(zeta_e), b=mp.nstr(e['b'], 25), ce=mp.nstr(e['ce'], 25), b_y_ce_en_la_caja=en_caja,
                          ramas_admisibles=len(adm),
                          es_la_de_menor_chi_programa=bool(sel['chi_programa'] == min(x['chi_programa'] for x in adm))),
                chi=dict(lateral=mp.nstr(e['chi']['articulo'], 15), estrecho=mp.nstr(e['chi']['estrecho'], 15),
                         codigo=mp.nstr(e['chi']['programa'], 15)),
                caja_codigo_cerrada=codigo, code_interior_de_Astra=pred['code_interior'], phi_d=mp.nstr(phid, 15),
                controles={k: mp.nstr(v, 3) for k, v in e['ctrl'].items()})


def caso_mixto(b, ct, best):
    p, sol = best['p'], best['solution']
    sg = dict(eta_u=int(p[8]), eta_d=int(p[9]), zeta_d=int(p[11]), eta_e=int(p[10]))
    par = dict(au=mp.mpf(p[0]), ad=mp.mpf(p[1]), phi1=mp.mpf(p[2]), phi2=mp.mpf(p[3]), cn=mp.mpf(p[5]), ml=mp.mpf(p[6]),
               mr=mp.mpf(p[7]))
    y_u, y_d = [mp.mpf(x) for x in b.Y_U], [mp.mpf(x) for x in b.Y_D]
    u = mp.sqrt(y_u[0] * y_u[1] * y_u[2] / par['au'])
    d = sg['zeta_d'] * mp.sqrt(y_d[0] * y_d[1] * y_d[2] / par['ad'])
    phid = mp.mpf(p[4])
    th = par['phi1'] - phid
    par['t'] = -u * mp.sin(th) / (d * mp.sin(phid))      # Im[(u - t d e^{i alpha}) e^{-i theta}] = 0
    _, vuelta = caja_codigo(b, par, sg, mp.mpf(sol[2]))
    signo_ce = 1 if sol[2] > 0 else -1
    zeta_e = int(sol[3])
    e = b.evaluar(par, sg, zeta_e, mp.mpf(sol[4]), signo_ce)
    ms = ct.masas(b, par, sg, zeta_e, mp.mpf(sol[4]), signo_ce)
    codigo, _ = caja_codigo(b, par, sg, e['ce'])
    rel = lambda x, y: abs(x - mp.mpf(y)) / max(abs(mp.mpf(y)), mp.mpf('1e-300'))
    dev = dict(chi_codigo=rel(e['chi']['programa'], best['public_chi']), chi_lateral=rel(e['chi']['articulo'], best['lateral']),
               mbb=rel(ms['mbb_meV'], best['mbb_meV']), b=rel(e['b'], sol[4]), ce=rel(e['ce'], sol[2]),
               delta_abs=abs((e['delta_grados'] - mp.mpf(best['delta']) + 180) % 360 - 180), vuelta_phi_d=abs(vuelta - phid))
    pasa = (dev['chi_codigo'] < mp.mpf('1e-6') and dev['chi_lateral'] < mp.mpf('1e-6') and dev['mbb'] < mp.mpf('1e-8')
            and dev['b'] < mp.mpf('1e-8') and dev['ce'] < mp.mpf('1e-8') and dev['delta_abs'] < mp.mpf('1e-7')
            and dev['vuelta_phi_d'] < mp.mpf('1e-30') and codigo)
    return dict(pasa=bool(pasa), t=mp.nstr(par['t'], 20), caja_codigo_cerrada=codigo,
                recalculado=dict(chi_codigo=mp.nstr(e['chi']['programa'], 15), chi_lateral=mp.nstr(e['chi']['articulo'], 15),
                                 chi_estrecho=mp.nstr(e['chi']['estrecho'], 15), delta=mp.nstr(e['delta_grados'], 15),
                                 mbb_meV=mp.nstr(ms['mbb_meV'], 15), m1_meV=mp.nstr(ms['m1_meV'], 15), ce=mp.nstr(e['ce'], 15)),
                desviaciones={k: mp.nstr(v, 3) for k, v in dev.items()},
                controles={k: mp.nstr(v, 3) for k, v in e['ctrl'].items()})


def principal():
    salida = dict(programa='control_condicional_mpmath.py', dps=DPS, terminado=False)
    try:
        exigir(len(sys.argv) == 4, 'uso: SALIDA_CONDICIONAL.json SHA256 RESIEMBRA_RESULTADO.json')
        datos = Path(sys.argv[1]).read_bytes()
        exigir(hashlib.sha256(datos).hexdigest() == sys.argv[2], 'huella de la salida condicional')
        resi = Path(sys.argv[3]).read_bytes()
        exigir(hashlib.sha256(resi).hexdigest() == RESIEMBRA_SHA, 'huella de la resiembra')
        cond = json.loads(datos)
        b, ct = cargar('base'), cargar('ct')
        mp.dps = DPS
        salida['condicional'] = []
        for res in cond.get('results', []):
            log(f"caja {res['id']}")
            salida['condicional'].append(caso_condicional(b, ct, res))
        if len(cond.get('results', [])) == 2:
            a, c = [{k: (mp.mpf(x['box'][k][0]) + mp.mpf(x['box'][k][1])) / 2 for k in NOMBRES} for x in cond['results']]
            salida['distancia_max_entre_cajas'] = mp.nstr(max(abs(a[k] - c[k]) for k in NOMBRES), 6)
        log('vector mixto de la resiembra')
        salida['mixto_resiembra'] = caso_mixto(b, ct, json.loads(resi)['results']['control']['best'])
        salida['errores_de_Astra'] = list(cond.get('errors', {}))
        salida['todos_pasan'] = (len(salida['condicional']) > 0 and all(x['pasa'] for x in salida['condicional'])
                                 and salida['mixto_resiembra']['pasa'])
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
