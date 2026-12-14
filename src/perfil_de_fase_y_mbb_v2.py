#!/usr/bin/env python3
"""Perfiles de chi^2 frente a delta_l y frente a m_bb en la textura UTZT-SO(10) de Chen, Jiang y Zhou (PRD 114, 055035).

Claude, 14 dic 2026. Cada valor es una COTA SUPERIOR del minimo de chi^2 con la condicion indicada: busqueda local con
muchas semillas, no un certificado global.

- Evaluador: so10_scan.py publico (revision 5895de5e), importado solo tras comprobar su SHA-256 y que coincide byte a byte
  con el del ZIP de la biblioteca. Se usan build_context, evaluate_solution, phy_from_evaluation, ou, od y sus constantes.
  No se usan su optimizador, MPI, figuras ni archivos externos.
- Raices internas (r1, r2, c_e): cubica de la nota (ec. cubic), con zeta_e = +-1 y ambos signos de c_e, SIN el filtro
  |c_e| < 100 del generador publico; el filtro se aplica despues como etiqueta (resultados con y sin el).
- chi^2: el del programa (constantes y errores del codigo) y, aparte, el del articulo con errores laterales (ecs. 20-22).
- Dominios: 'programa' (limites globales del codigo) y 'tabla_I' (intervalos de la tabla I del articulo).
- Signos: (eta_u, eta_d) en {+-1}^2, eta_e = -1, xi_d = -1 (xi_d es redundante por simetria).
- Semillas: filas de la tabla publica (mm), testigos A-I, puntos al azar y, en una segunda pasada, continuacion desde
  los blancos vecinos.

v2 (1156): ventana y distancia explicitas; cada mejor chi con su fila; continuacion con la rama de la vecina y la mejor con |c_e| < 100;
contadores de intentos y paradas; marcas de borde e interior; el dominio amplio reutiliza los puntos interiores del reducido;
prueba2 de m_bb, ambos dominios y continuacion.
Uso: python perfil_de_fase_y_mbb_v2.py [--prueba | --prueba2] [--trabajos N] [--tope SEGUNDOS] [--salida CARPETA]
Progreso cada ~20 s por stderr. Escribe resultados.jsonl y resumen.json en la carpeta de salida, que debe ser nueva.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import argparse
import hashlib
import importlib.util
import io
import json
import math
import multiprocessing as mpc
import sys
import time
import zipfile
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
T0 = time.monotonic()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SO_PATH = ROOT / 'Astra' / 'UTZT_20261214' / 'referencia' / 'so10_scan.py'
ZIP_PATH = ROOT / 'common' / 'biblioteca' / 'original' / 'UTZT_SO10_5895de5e.zip'
TESTIGOS_PATH = ROOT / 'Astra' / 'UTZT_20261214' / 'revision_01' / 'testigos.json'
REV = '5895de5e1a34de49df43df7e4ccbb7198ef87c29'
SO_SHA = 'fb5a2afa5d418aa84ff5fe598fa4bbdfa1a291563569a55713c5926bb21a32fd'
MM_SHA = '77c58b8ef2eb1d827a6bb4e0985cdf1d686c69baf7db7c05e75850268358f525'
TESTIGOS_SHA = '6401a4d42ab7653e7226686d15f4996839164b918f3168d02aab78713b002a40'
YT, YB = 0.428, 0.0057
PI = math.pi
# Optimizacion en x = (A_u, A_d, phi1, phi2, phi_d, log10 c_nu, m_L, m_R).
DOMINIOS = {
    'programa': [(0.08, YT * (1 - 1e-9)), (0.0008, YB * (1 - 1e-9)), (-2 * PI, 2 * PI), (-2 * PI, 2 * PI),
                 (0.0002, PI - 0.0002), (-2.0, math.log10(15.0)), (12.0, 35.0), (0.4, 1.7)],
    'tabla_I': [(1e-4 * YT, YT * (1 - 1e-9)), (1e-4 * YB, YB * (1 - 1e-9)), (-2 * PI, 2 * PI), (-2 * PI, 2 * PI),
                (0.0002, PI - 0.0002), (-2.0, math.log10(15.0)), (0.1, 100.0), (0.1, 100.0)]}
# Limites globales del codigo para la etiqueta 'dentro_del_programa' (phi1, phi2 reducidas a [-pi, pi]).
GLOBAL_PROGRAMA = [(0.08, 0.58), (0.0008, 0.012), (-PI, PI), (-PI, PI), (0.0002, PI), (0.01, 15.0), (12.0, 35.0), (0.4, 1.7)]
SECTORES = [(1.0, 1.0), (1.0, -1.0), (-1.0, 1.0), (-1.0, -1.0)]
ETA_E, XI_D = -1.0, -1.0
# (central, error superior, error inferior): q12, q13, q23, dq en grados; s12, s13, s23; d21, d31 en eV^2. Ecs. (20)-(22).
ARTICULO = [(13.028, .034, .034), (0.2408, .0074, .0074), (2.783, .034, .034), (69.16, 3.09, 3.09), (.3036, .0064, .0064),
            (.02249, .00057, .00057), (.470, .017, .014), (7.388e-5, 7.8e-7, 7.8e-7), (2.509e-3, 2.7e-5, 2.5e-5)]
ESQUEMA_D = [10.0, 2.0, 0.3, 0.03]          # grados
ESQUEMA_M = [0.05, 0.01, 0.002, 0.0003]     # meV
TOL = {'fase': 0.1, 'mbb': 0.0005}
MAX_NFEV = 60
PENAL = np.full(10, 1e3)
SO = TABLA = TESTIGOS = None


def log(msg):
    print(f'[{time.monotonic() - T0:7.1f} s] {msg}', file=sys.stderr, flush=True)


def exigir(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def cargar():
    """Carga so10_scan tras comprobar huellas, la tabla mm y los testigos."""
    global SO, TABLA, TESTIGOS
    src = SO_PATH.read_bytes()
    exigir(sha(src) == SO_SHA, 'huella de so10_scan.py')
    with zipfile.ZipFile(ZIP_PATH) as z:
        exigir(z.read(f'UTZT_SO10-{REV}/Code/so10_scan.py') == src, 'so10_scan.py difiere del ZIP')
        raw = z.read(f'UTZT_SO10-{REV}/Data/optimized_good_mm.dat')
    exigir(sha(raw) == MM_SHA, 'huella de la tabla mm')
    spec = importlib.util.spec_from_file_location('so10_scan', SO_PATH)
    mod = importlib.util.module_from_spec(spec)
    sys.modules['so10_scan'] = mod
    spec.loader.exec_module(mod)
    SO = mod
    TABLA = np.loadtxt(io.BytesIO(raw), skiprows=1)
    exigir(TABLA.shape == (21135, 22), 'forma de la tabla')
    t = TESTIGOS_PATH.read_bytes()
    exigir(sha(t) == TESTIGOS_SHA, 'huella de testigos.json')
    TESTIGOS = json.loads(t)


def vector(x, signos):
    au, ad, p1, p2, pd, lcv, ml, mr = (float(v) for v in x)
    return [au, ad, p1, p2, pd, 10.0 ** lcv, ml, mr, signos[0], signos[1], ETA_E, XI_D]


def x_de_p(p):
    return np.array([p[0], p[1], p[2], p[3], p[4], math.log10(p[5]), p[6], p[7]], dtype=float)


def vector_de_testigo(a):
    """Misma conversion que public_check (revisada en 1150): phi_d = (alpha - arg z) mod pi."""
    ru, rd, al, be, t, cn, ml, mr = (float(a[k]) for k in ('ru', 'rd', 'alpha', 'beta', 't', 'cn', 'ml', 'mr'))
    u = math.sqrt(SO.UBF * SO.CBF / ru)
    d = a['sign'][2] * math.sqrt(SO.DBF * SO.SBF / rd)
    z = complex(u - t * d * math.cos(al), -t * d * math.sin(al))
    pd = (al - math.atan2(z.imag, z.real)) % PI
    return [ru * SO.TBF, rd * SO.BBF, math.remainder(al, 2 * PI), math.remainder(be, 2 * PI), pd, cn, ml, mr,
            float(a['sign'][0]), float(a['sign'][1]), float(a['sign'][3]), XI_D]


def raices(ctx):
    """Raices reales de la cubica en b para zeta_e = +-1; devuelve (r1, r2, c_e, zeta_e, b) con c_e^2 >= 0."""
    U, D, W = ctx.yu.real, ctx.yd.real, ctx.yd.imag
    out = []
    for ze in (1.0, -1.0):
        ell = ze * np.array([-ctx.eta_e * SO.EBF, ctx.eta_e * SO.MUBF, SO.TAUBF])
        s1, s2, s3 = ell.sum(), (ell * ell).sum(), ell.prod()
        tu, td = np.trace(U), np.trace(D)
        a0, a1 = s1 / tu, -td / tu
        V0, V1 = a0 * U, a1 * U + D
        w2 = (W * W).sum()
        c0 = (s2 - (V0 * V0).sum()) / w2
        c1 = -2.0 * (V0 * V1).sum() / w2
        c2 = -(V1 * V1).sum() / w2
        w12 = W[0, 1] ** 2
        i0 = V0[0, 1] ** 2 + c0 * w12
        i1 = 2.0 * V0[0, 1] * V1[0, 1] + c1 * w12
        i2 = V1[0, 1] ** 2 + c2 * w12
        coef = [V1[2, 2] * i2, V0[2, 2] * i2 + V1[2, 2] * i1, V0[2, 2] * i1 + V1[2, 2] * i0, V0[2, 2] * i0 + s3]
        escala = max(abs(c) for c in coef)
        while len(coef) > 1 and abs(coef[0]) < 1e-14 * escala:
            coef = coef[1:]
        if len(coef) < 2:
            continue
        for b in np.roots(coef):
            if abs(b.imag) > 1e-9 * max(1.0, abs(b.real)):
                continue
            b = float(b.real)
            ce2 = c0 + c1 * b + c2 * b * b
            if ce2 < 0.0 or abs(b - 1.0) < 1e-12:
                continue
            a = a0 + a1 * b
            r1, r2 = -a / (b - 1.0), 1.0 + 4.0 / (b - 1.0)
            for s in (-1.0, 1.0):
                out.append((r1, r2, s * math.sqrt(ce2), ze, b))
    return out


def tirones_quark(ctx):
    """Replica de chi2_quark del programa, por componentes; devuelve tirones y angulos en radianes."""
    v = SO.ou(ctx.au, ctx.eta_u).T @ np.diag([1.0, np.exp(1j * ctx.phi1), np.exp(1j * ctx.phi2)]) @ SO.od(ctx.ad, ctx.eta_d)
    q12 = math.atan(abs(v[0, 1]) / abs(v[0, 0]))
    q13 = math.asin(float(np.clip(abs(v[0, 2]), -1.0, 1.0)))
    q23 = math.atan(abs(v[1, 2]) / abs(v[2, 2]))
    z = v[0, 0] * v[2, 2] * np.conj(v[0, 2]) * np.conj(v[2, 0]) + abs(v[0, 0] * v[2, 2] * v[0, 2]) ** 2 / (1.0 - abs(v[0, 2]) ** 2)
    dq = float(np.angle(z))
    t = [(q12 - SO.Q_THETA_12) / SO.Q_THETA_12_ER, (q13 - SO.Q_THETA_13) / SO.Q_THETA_13_ER,
         (q23 - SO.Q_THETA_23) / SO.Q_THETA_23_ER, (dq - SO.Q_DELTA_CP) / SO.Q_DELTA_CP_ER]
    return t, (q12, q13, q23, dq)


def medir(ctx, sol):
    """Evalua una raiz: tirones del programa, chi^2 del articulo, predicciones y control de masas cargadas."""
    r1, r2, ce = sol[:3]
    ye = ((r2 + 3.0) * ctx.yd.real - 4.0 * r1 * ctx.yu.real) / (r2 - 1.0) + 1j * ce * ctx.yd.imag
    m = np.sort(abs(np.linalg.eigvalsh(ye)))
    carg = float(max(abs(m / np.array([SO.EBF, SO.MUBF, SO.TAUBF]) - 1.0)))
    ev = SO.evaluate_solution(ctx, (r1, r2, ce))
    phy = SO.phy_from_evaluation(ev)
    tq, ang = tirones_quark(ctx)
    m3, m2, m1 = ev.masses
    tl = [(math.sin(ev.vt12) ** 2 - SO.V_THETA_12) / SO.V_THETA_12_ER, (math.sin(ev.vt13) ** 2 - SO.V_THETA_13) / SO.V_THETA_13_ER,
          (math.sin(ev.vt23) ** 2 - SO.V_THETA_23) / SO.V_THETA_23_ER, (m2 - m1 - SO.DELTA_MS_21) / SO.DELTA_MS_21_ER,
          (m3 - m1 - SO.DELTA_MS_31) / SO.DELTA_MS_31_ER]
    obs = [math.degrees(a) for a in ang] + [math.sin(ev.vt12) ** 2, math.sin(ev.vt13) ** 2, math.sin(ev.vt23) ** 2, m2 - m1, m3 - m1]
    art = sum(((x - c) / (up if x > c else dn)) ** 2 for x, (c, up, dn) in zip(obs, ARTICULO))
    return dict(tirones=np.array(tq + tl), chi=float(ev.chi_total), chi_articulo=float(art), delta=float(phy[6]),
                mbb_meV=1000.0 * float(phy[2]), m1_meV=1000.0 * float(phy[1]), MN1=float(phy[3]), MN3=float(phy[4]),
                J=float(phy[5]), cargadas=carg, obs=obs)


def angdif(a, b):
    return (a - b + 180.0) % 360.0 - 180.0


def valor(med, tipo):
    return med['delta'] if tipo == 'fase' else med['mbb_meV']


def distancia(med, tipo, blanco):
    return angdif(med['delta'], blanco) if tipo == 'fase' else med['mbb_meV'] - blanco


def elegir(cands, rama):
    """Raiz de la misma rama: igual zeta_e y signo de c_e, b mas cercana a la de referencia."""
    mejor = None
    for c in cands:
        if c[3] != rama['zeta_e'] or (c[2] > 0) != rama['ce_pos']:
            continue
        if mejor is None or abs(c[4] - rama['b']) < abs(mejor[4] - rama['b']):
            mejor = c
    return mejor


CONT = {}


def contar(k, n=1):
    CONT[k] = CONT.get(k, 0) + n


def residuos(x, signos, rama, tipo, blanco, sigma):
    try:
        ctx = SO.build_context(vector(x, signos))
        sol = elegir(raices(ctx), rama)
        if sol is None:
            contar('evaluaciones_sin_rama')
            return PENAL
        med = medir(ctx, sol)
        r = np.r_[med['tirones'], distancia(med, tipo, blanco) / sigma]
        if np.all(np.isfinite(r)):
            return r
        contar('evaluaciones_no_finitas')
        return PENAL
    except Exception:
        contar('evaluaciones_fallidas')
        return PENAL


def dentro(x, caja):
    return all(lo <= v <= hi for v, (lo, hi) in zip(x, caja))


def dentro_tabla_I_abierta(xr):
    au, ad, _, _, pd, cv, ml, mr = xr
    return bool(0 < au < YT and 0 < ad < YB and 0 < pd < PI and 0.01 < cv < 15 and 0.1 < ml < 100 and 0.1 < mr < 100)


NOMBRES = ('A_u', 'A_d', 'phi1', 'phi2', 'phi_d', 'log10_cnu', 'm_L', 'm_R')


def ajustar(x0, signos, rama, tipo, blanco, dominio):
    """Cuatro etapas de penalizacion creciente con least_squares. Devuelve (registro o None, motivo)."""
    from scipy.optimize import least_squares
    caja = DOMINIOS[dominio]
    lo = np.array([c[0] for c in caja])
    hi = np.array([c[1] for c in caja])
    x = np.clip(np.asarray(x0, dtype=float), lo + 1e-12 * (hi - lo), hi - 1e-12 * (hi - lo))
    esquema = ESQUEMA_D if tipo == 'fase' else ESQUEMA_M
    sin_converger = 0
    for k, sigma in enumerate(esquema):
        try:
            res = least_squares(residuos, x, bounds=(lo, hi), args=(signos, rama, tipo, blanco, sigma), x_scale='jac',
                                max_nfev=MAX_NFEV, ftol=1e-12, xtol=1e-12, gtol=1e-12)
        except Exception:
            return None, 'fallo_del_minimizador'
        if res.status <= 0:
            sin_converger += 1
        x = res.x
        try:
            ctx = SO.build_context(vector(x, signos))
            sol = elegir(raices(ctx), rama)
            if sol is None:
                return None, 'rama_perdida'
            rama = dict(rama, b=sol[4])
            med = medir(ctx, sol)
        except Exception:
            return None, 'evaluacion_final_fallida'
        if k == 0 and med['chi'] > 50.0:
            return None, 'parado_por_chi_inicial_alto'
    contar('etapas_sin_converger', sin_converger)
    p = vector(x, signos)
    xr = [p[0], p[1], math.remainder(p[2], 2 * PI), math.remainder(p[3], 2 * PI), p[4], p[5], p[6], p[7]]
    t_ratio = float(ctx.yu[0, 1].imag / ctx.yd[0, 1].imag) if ctx.yd[0, 1].imag != 0 else float('nan')
    dist = distancia(med, tipo, blanco)
    borde = [NOMBRES[i] for i in range(8) if NOMBRES[i] not in ('phi1', 'phi2')
             and (x[i] - lo[i] <= 1e-9 * (hi[i] - lo[i]) or hi[i] - x[i] <= 1e-9 * (hi[i] - lo[i]))]
    acept = bool(abs(dist) <= TOL[tipo] and med['cargadas'] < 1e-7)
    reg = dict(tipo=tipo, blanco=blanco, dominio=dominio, aceptado=acept, distancia=dist, ventana=TOL[tipo],
               chi=med['chi'], chi_articulo=med['chi_articulo'], delta=med['delta'], mbb_meV=med['mbb_meV'], m1_meV=med['m1_meV'],
               MN1=med['MN1'], MN3=med['MN3'], J=med['J'], r1=sol[0], r2=sol[1], ce=sol[2], zeta_e=sol[3], b=sol[4],
               ce_menor_100=bool(abs(sol[2]) < 100.0), en_borde=borde, etapas_sin_converger=sin_converger,
               dentro_del_programa=bool(dentro(xr, GLOBAL_PROGRAMA)), dentro_tabla_I_abierta=dentro_tabla_I_abierta(xr),
               cargadas=med['cargadas'], obs=med['obs'], p=[float(v) for v in xr] + list(p[8:]),
               testigo=dict(ru=xr[0] / YT, rd=xr[1] / YB, alpha=xr[2], beta=xr[3], t=t_ratio, cn=xr[5], ml=xr[6], mr=xr[7],
                            sign=[int(p[8]), int(p[9]), int(XI_D), int(ETA_E), int(sol[3])], ce=1 if sol[2] > 0 else -1, b0=sol[4]))
    return reg, 'aceptado' if acept else 'fuera_de_ventana_o_cargadas'


def arrancar(p, signos, raiz, rama, tipo, blanco, dominio):
    """Rama de partida: la transmitida (continuacion), la de la raiz guardada o la de menor chi^2 + penalizacion."""
    if rama is None:
        try:
            ctx = SO.build_context(p)
            cands = raices(ctx)
        except Exception:
            return None, 'semilla_no_evaluable'
        if not cands:
            return None, 'semilla_sin_raices'
        if raiz is not None:
            c = min(cands, key=lambda c: abs(c[0] - raiz[0]) + abs(c[1] - raiz[1]) + abs(c[2] - raiz[2]) / 100.0)
        else:
            sigma = (ESQUEMA_D if tipo == 'fase' else ESQUEMA_M)[0]
            def puntua(c):
                try:
                    m = medir(ctx, c)
                    return m['chi'] + (distancia(m, tipo, blanco) / sigma) ** 2
                except Exception:
                    return float('inf')
            c = min(cands, key=puntua)
        rama = dict(zeta_e=c[3], ce_pos=c[2] > 0, b=c[4])
    return ajustar(x_de_p(p), signos, rama, tipo, blanco, dominio)


def semillas(tipo, blanco, dominio, n_tabla, n_azar, rng):
    caja = DOMINIOS[dominio]
    col = 17 if tipo == 'fase' else 13
    v = TABLA[:, col] if tipo == 'fase' else 1000.0 * TABLA[:, col]
    d = np.array([angdif(a, blanco) for a in v]) / 15.0 if tipo == 'fase' else (v - blanco) / 0.05
    orden = np.argsort(TABLA[:, 0] + d * d)
    out, elegidas = [], []
    for i in orden:
        row = TABLA[i]
        x = np.array([row[1], row[2], row[3], row[4], row[5], math.log10(row[6]), row[7], row[8]])
        if any(np.linalg.norm((x - e) / np.array([hi - lo for lo, hi in caja])) < 1e-3 for e in elegidas):
            continue
        elegidas.append(x)
        out.append((list(row[1:9]) + list(row[18:22]), (row[18], row[19]), tuple(row[9:12]), None))
        if len(out) >= n_tabla:
            break
    for k in sorted(TESTIGOS):
        p = vector_de_testigo(TESTIGOS[k])
        out.append((p, (p[8], p[9]), None, None))
    for s in SECTORES:
        for _ in range(n_azar):
            x = [rng.uniform(lo, hi) for lo, hi in caja]
            out.append((vector(x, s), s, None, None))
    return out


def tarea(args):
    pasada, idx, tipo, blanco, dominio, extra, n_tabla, n_azar, semilla = args
    CONT.clear()
    np.seterr(all='ignore')
    rng = np.random.default_rng(semilla)
    lista = [] if pasada == 2 else semillas(tipo, blanco, dominio, n_tabla, n_azar, rng)
    for p, rama in extra:
        lista.append((p, (p[8], p[9]), None, dict(rama)))
    regs, motivos = [], {}
    for k, (p, signos, raiz, rama) in enumerate(lista):
        try:
            r, motivo = arrancar(list(p), tuple(signos), raiz, rama, tipo, blanco, dominio)
        except Exception:
            r, motivo = None, 'excepcion_en_el_arranque'
        motivos[motivo] = motivos.get(motivo, 0) + 1
        if r is not None:
            r['pasada'], r['id'] = pasada, f'{pasada}-{idx}-{k}'
            regs.append(r)
    return dict(pasada=pasada, idx=idx, tipo=tipo, blanco=blanco, dominio=dominio, intentos=len(lista), motivos=motivos,
                contadores=dict(CONT), registros=regs)


def autocontrol():
    """A y B como en public_check; suma de tirones; raices guardadas de 300 filas al azar de la tabla."""
    out = {}
    for k, chi, dl in (('A', 0.729701536, 89.99999089), ('B', 4.18768906, 269.99999027)):
        p = vector_de_testigo(TESTIGOS[k])
        ctx = SO.build_context(p)
        meds = [(medir(ctx, c), c) for c in raices(ctx)]
        m, c = min(meds, key=lambda mc: mc[0]['chi'])
        exigir(abs(m['chi'] - chi) < 1e-6 and abs(m['delta'] - dl) < 1e-6, f'reproduccion de {k}')
        exigir(abs(float(np.sum(m['tirones'] ** 2)) / m['chi'] - 1.0) < 1e-10, f'suma de tirones en {k}')
        out[k] = dict(chi=m['chi'], chi_articulo=m['chi_articulo'], delta=m['delta'], ce=c[2], zeta_e=c[3], b=c[4])
    rng = np.random.default_rng(20261214)
    peor, fallos = 0.0, 0
    for i in rng.choice(len(TABLA), 300, replace=False):
        row = TABLA[i]
        ctx = SO.build_context(list(row[1:9]) + list(row[18:22]))
        guardada = row[9:12]
        c = min(raices(ctx), key=lambda c: abs(c[0] - guardada[0]) / abs(guardada[0]) + abs(c[1] - guardada[1]) / abs(guardada[1])
                + abs(c[2] - guardada[2]) / max(1.0, abs(guardada[2])), default=None)
        if c is None or abs(c[0] / guardada[0] - 1) > 1e-6 or abs(c[1] / guardada[1] - 1) > 1e-6 or abs(c[2] / guardada[2] - 1) > 1e-6:
            fallos += 1
            continue
        peor = max(peor, abs(medir(ctx, c)['chi'] - row[0]))
    exigir(fallos == 0 and peor < 1e-6, f'raices de la tabla: {fallos} sin pareja, diferencia de chi {peor}')
    out['tabla'] = dict(filas=300, sin_pareja=fallos, max_dif_chi=peor)
    return out


def ficha(r, origen):
    return dict(id=r['id'], dominio_origen=origen, chi=r['chi'], chi_articulo=r['chi_articulo'], distancia=r['distancia'],
                delta=r['delta'], mbb_meV=r['mbb_meV'], ce=r['ce'], ce_menor_100=r['ce_menor_100'], en_borde=r['en_borde'],
                dentro_del_programa=r['dentro_del_programa'], dentro_tabla_I_abierta=r['dentro_tabla_I_abierta'])


def resumir(registros, blancos):
    """Por blanco: mejor chi del programa, mejor con |c_e| < 100, mejor interior y mejor chi lateral, cada uno con su fila.
    Para tabla_I se reutilizan los puntos del dominio del programa que estan dentro de la tabla I abierta."""
    por = {}
    for r in registros:
        if r['aceptado']:
            por.setdefault((r['tipo'], r['blanco']), []).append(r)
    tabla = {}
    for tipo, blanco, dominio in blancos:
        rs = por.get((tipo, blanco), [])
        if dominio == 'programa':
            cand = [r for r in rs if r['dominio'] == 'programa']
            interior = [r for r in cand if r['dentro_del_programa'] and not r['en_borde']]
        else:
            cand = [r for r in rs if r['dominio'] == 'tabla_I' or r['dentro_tabla_I_abierta']]
            interior = [r for r in cand if r['dentro_tabla_I_abierta'] and not r['en_borde']]
        e = dict(aceptados=len(cand))
        for nombre, grupo, clave in (('mejor', cand, 'chi'), ('mejor_ce_menor_100', [r for r in cand if r['ce_menor_100']], 'chi'),
                                     ('mejor_interior', interior, 'chi'), ('mejor_lateral', cand, 'chi_articulo')):
            mejor = min(grupo, key=lambda r: r[clave]) if grupo else None
            e[nombre] = ficha(mejor, mejor['dominio']) if mejor is not None else None
        tabla[f'{tipo}|{blanco}|{dominio}'] = e
    return tabla


def principal():
    ap = argparse.ArgumentParser()
    g = ap.add_mutually_exclusive_group()
    g.add_argument('--prueba', action='store_true', help='fase 90 y 270 en el programa (la de la 1155)')
    g.add_argument('--prueba2', action='store_true', help='m_bb 1,275 y 1,300 y fase 330 y 335, ambos dominios, con continuacion')
    ap.add_argument('--trabajos', type=int, default=max(1, (os.cpu_count() or 2) - 1))
    ap.add_argument('--tope', type=float, default=3600.0)
    ap.add_argument('--salida', type=str, default=None)
    a = ap.parse_args()
    try:
        import scipy.optimize  # noqa: F401
    except Exception:
        raise SystemExit('Falta scipy')
    salida = Path(a.salida) if a.salida else HERE / time.strftime('perfil_v2_salida_%Y%m%d_%H%M%S')
    salida.mkdir(parents=False, exist_ok=False)
    cargar()
    log('autocontrol')
    resumen = dict(programa='perfil_de_fase_y_mbb_v2.py', revision=REV, numpy=np.__version__, python=sys.version.split()[0],
                   trabajos=a.trabajos, prueba=a.prueba, prueba2=a.prueba2, autocontrol=autocontrol(), terminado=False,
                   nota='Cada mejor chi es una cota superior del minimo en la ventana |distancia| <= ventana alrededor del blanco, '
                        'no en el valor exacto; los huecos sin punto aceptado no son cotas inferiores.')
    log(f"autocontrol conforme: {json.dumps(resumen['autocontrol'])}")
    if a.prueba:
        blancos = [('fase', 90.0, 'programa'), ('fase', 270.0, 'programa')]
        n_tabla, n_azar, segunda = 2, 0, False
    elif a.prueba2:
        blancos = [(t, b, d) for d in DOMINIOS for t, b in (('mbb', 1.275), ('mbb', 1.3), ('fase', 330.0), ('fase', 335.0))]
        n_tabla, n_azar, segunda = 2, 0, True
    else:
        blancos = [('fase', float(d), dom) for dom in DOMINIOS for d in range(0, 360, 5)]
        blancos += [('mbb', round(0.60 + 0.025 * k, 3), dom) for dom in DOMINIOS for k in range(41)]
        n_tabla, n_azar, segunda = 6, 2, True
    claves = set(blancos)
    mejores, mejores_ce = {}, {}
    estad = dict(intentos=0, motivos={}, contadores={}, tareas_hechas={1: 0, 2: 0}, tareas_previstas={1: len(blancos), 2: 0})
    hechas_p1 = set()
    ctx_mp = mpc.get_context('spawn')
    f = (salida / 'resultados.jsonl').open('x', encoding='utf-8')
    ultimo = time.monotonic()
    parado = False
    for pasada in (1, 2):
        if pasada == 1:
            tareas = [(1, i, t, b, d, [], n_tabla, n_azar, 1000 + i) for i, (t, b, d) in enumerate(blancos)]
        else:
            if not segunda or parado:
                break
            tareas = []
            for i, (t, b, d) in enumerate(blancos):
                paso = 5.0 if t == 'fase' else 0.025
                extra = []
                for s in (-1, 1):
                    v = (t, round((b + s * paso) % 360.0, 3) if t == 'fase' else round(b + s * paso, 3), d)
                    if v not in claves:
                        continue
                    for tabla_m in (mejores, mejores_ce):
                        r, yo = tabla_m.get(v), tabla_m.get((t, b, d))
                        if r is not None and (yo is None or r['chi'] < yo['chi'] - 0.1):
                            extra.append((r['p'], dict(zeta_e=r['zeta_e'], ce_pos=r['ce'] > 0, b=r['b'])))
                if extra:
                    tareas.append((2, i, t, b, d, extra, 0, 0, 5000 + i))
            estad['tareas_previstas'][2] = len(tareas)
        log(f'pasada {pasada}: {len(tareas)} tareas con {a.trabajos} procesos')
        with ctx_mp.Pool(a.trabajos, initializer=cargar) as pool:
            for out in pool.imap_unordered(tarea, tareas):
                estad['tareas_hechas'][pasada] += 1
                if pasada == 1:
                    hechas_p1.add((out['tipo'], out['blanco'], out['dominio']))
                estad['intentos'] += out['intentos']
                for k, v in out['motivos'].items():
                    estad['motivos'][k] = estad['motivos'].get(k, 0) + v
                for k, v in out['contadores'].items():
                    estad['contadores'][k] = estad['contadores'].get(k, 0) + v
                clave = (out['tipo'], out['blanco'], out['dominio'])
                for r in out['registros']:
                    f.write(json.dumps(r) + '\n')
                    if r['aceptado']:
                        if clave not in mejores or r['chi'] < mejores[clave]['chi']:
                            mejores[clave] = r
                        if r['ce_menor_100'] and (clave not in mejores_ce or r['chi'] < mejores_ce[clave]['chi']):
                            mejores_ce[clave] = r
                f.flush()
                if time.monotonic() - ultimo > 20:
                    ultimo = time.monotonic()
                    log(f"pasada {pasada}: {estad['tareas_hechas'][pasada]}/{len(tareas)} tareas; {estad['intentos']} intentos; "
                        f"ultima {clave}: {min([r['chi'] for r in out['registros'] if r['aceptado']], default=float('nan')):.4f}")
                if time.monotonic() - T0 > a.tope:
                    log('tope de tiempo: se detiene')
                    parado = True
                    pool.terminate()
                    break
        if parado:
            break
    f.close()
    registros = [json.loads(l) for l in (salida / 'resultados.jsonl').read_text(encoding='utf-8').splitlines()]
    tabla = resumir(registros, blancos)
    resumen['perfil'] = tabla
    resumen['estadistica'] = estad
    resumen['tareas_ausentes_pasada_1'] = [list(b) for b in blancos if b not in hechas_p1]
    resumen['fase_chi_menor_4'] = {d: {n: sorted(float(k.split('|')[1]) for k, e in tabla.items()
                                                  if k.startswith('fase|') and k.endswith('|' + d) and e[n] is not None and e[n]['chi'] < 4)
                                       for n in ('mejor', 'mejor_ce_menor_100', 'mejor_interior')} for d in DOMINIOS}
    resumen['terminado'] = not parado
    resumen['segundos'] = round(time.monotonic() - T0, 1)
    (salida / 'resumen.json').open('x', encoding='utf-8').write(json.dumps(resumen, indent=1))
    print(json.dumps(resumen, indent=1))


if __name__ == '__main__':
    principal()
