"""Contraste de dos extensiones leptónicas de la misma clase de quarks.
Parte del de Claude a24b95c5, con los siete datos de la nueva prueba,
cuatro coordenadas comunes, signos opuestos de c_e y separación > 20 grados.
Exige 4 < chi^2 < 10 en las tres convenciones. Entrada con SHA256.
No importa la prueba de
intervalos. La reconstrucción directa usa mpmath con 120 dígitos.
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
CC = ('control_condicional_mpmath.py', '5774357df12566fcb126382d5c22169272d4c328a85ff23e607cc757158500a4')
DPS = 120
FIJOS = (('q12','13.03481336699'),('q13','0.2428189672173'),('q23','2.780887091246'),('s12','0.2982616303186'),('s13','0.02271022919381'),('d21','7.38176089159e-5'),('d31','0.002511287008669'))
ORDEN = ('q12', 'q13', 'q23', 'dq', 's12', 's13', 's23', 'd21', 'd31')


def log(msg):
    print(f'[{time.monotonic() - T0:6.1f} s] {msg}', file=sys.stderr, flush=True)


def exigir(ok, msg):
    if not ok:
        raise ValueError(msg)


def cargar_cc():
    ruta = HERE / CC[0]
    exigir(hashlib.sha256(ruta.read_bytes()).hexdigest() == CC[1], 'huella de control_condicional_mpmath.py')
    spec = importlib.util.spec_from_file_location('control_condicional', ruta)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def evaluar(cc, b, res):
    """Mismo punto medio, signos y rama que caso_condicional de 5774357d; devuelve la evaluacion completa."""
    m = {k: (mp.mpf(res['box'][k][0]) + mp.mpf(res['box'][k][1])) / 2 for k in cc.NOMBRES}
    par = dict(au=m['ru'] * mp.mpf(b.Y_U[2]), ad=m['rd'] * mp.mpf(b.Y_D[2]), phi1=m['alpha'], phi2=m['beta'], t=m['t'],
               cn=m['cn'], ml=m['ml'], mr=m['mr'])
    sg = dict(eta_u=1, eta_d=1, zeta_d=1, eta_e=-1)
    e = b.evaluar(par, sg, 1, m['b'], 1 if m['ce'] > 0 else -1)
    obs = {k: (mp.degrees(e['obs'][k]) if k in ('q12', 'q13', 'q23', 'dq') else e['obs'][k]) for k in ORDEN}
    return m, e, obs


def principal():
    salida = dict(programa='contraste_misma_clase.py', dps=DPS, terminado=False)
    try:
        exigir(len(sys.argv) == 3, 'uso: SALIDA_PAIRED.json SHA256')
        datos = Path(sys.argv[1]).read_bytes()
        exigir(hashlib.sha256(datos).hexdigest() == sys.argv[2], 'huella de la salida de same_class_certificate')
        par_out = json.loads(datos)
        exigir(len(par_out.get('results', [])) == 2, 'no hay dos cajas en la salida')
        exigir(par_out['control'] and par_out['fixed']==dict(FIJOS),'siete objetivos')
        cc = cargar_cc()
        b, ct = cc.cargar('base'), cc.cargar('ct')
        mp.dps = DPS
        cc.CENTRALES = FIJOS          # los siete objetivos de same_class_certificate en lugar de los centrales impresos
        casos, evals = [], []
        for res in par_out['results']:
            log(f"caja {res['id']}")
            casos.append(cc.caso_condicional(b, ct, res))
            evals.append(evaluar(cc, b, res))
        (m1, e1, o1), (m2, e2, o2) = evals
        p1, p2 = [res['prediction'] for res in par_out['results']]
        dif = {k: abs(o1[k] - o2[k]) / abs(o1[k]) for k in ORDEN}
        extra = []
        for o, e, p in ((o1, e1, p1), (o2, e2, p2)):
            extra.append(dict(delta_q=cc.dentro(o['dq'], cc.intervalo(p['delta_q']), cc.TOL_PRED),
                              chi_estrecho=cc.dentro(e['chi']['estrecho'], cc.intervalo(p['chi_narrow']), cc.TOL_PRED),
                              chi_codigo=cc.dentro(e['chi']['programa'], cc.intervalo(p['chi_code']), cc.TOL_PRED),
                              tres_chi_entre_4_y_10=bool(all(4 < v < 10 for v in e['chi'].values()))))
        sep = dict(delta_grados=e1['delta_grados'] - e2['delta_grados'],
                   mbb_meV=mp.mpf(casos[0]['recalculado']['mbb_meV']) - mp.mpf(casos[1]['recalculado']['mbb_meV']),
                   signos_phi1=int(mp.sign(m1['alpha']) * mp.sign(m2['alpha'])))
        pareja = (max(dif.values()) < mp.mpf('1e-20') and all(all(x.values()) for x in extra)
                  and sep['delta_grados'] < -20 and abs(sep['mbb_meV'])>0 and sep['signos_phi1'] == 1
                  and m1['ce']<0<m2['ce'] and m1['t']<0<m2['t']
                  and all(m1[k]==m2[k] for k in ('ru','rd','alpha','beta')))
        salida.update(casos=casos, comprobaciones_extra=extra,
                      nueve_observables={k: mp.nstr(o1[k], 20) for k in ORDEN},
                      diferencias_relativas_entre_ramas={k: mp.nstr(v, 3) for k, v in dif.items()},
                      separacion={k: (mp.nstr(v, 12) if not isinstance(v, int) else v) for k, v in sep.items()},
                      pareja_pasa=bool(pareja))
        salida['todos_pasan'] = bool(pareja and all(c['pasa'] for c in casos))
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
