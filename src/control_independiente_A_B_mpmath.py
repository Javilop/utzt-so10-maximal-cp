#!/usr/bin/env python3
"""Control independiente de los casos A y B de la nota UTZT (Claude, 14 dic 2026).

Método propio, distinto del programa de los autores, de intervalos.py y maximal.py del ZIP
y de los intervalos enteros de Astra:
  * aritmética decimal de 120 cifras (mpmath), repetida a 160 en los signos decisivos;
  * matrices de quarks construidas con la ec. (phase) de la nota a partir de testigos.json;
  * cúbica de leptones cargados resuelta con polyroots sobre coeficientes exactos,
    listando todas las ramas (zeta_e = +-1, todas las raíces reales, ambos signos de c_e);
  * observables solo con invariantes: proyectores espectrales por interpolación de Lagrange,
    |U|^2 = tr(Q_a P_i), J = Im tr(Q_1 P_1 Q_2 P_2), delta = atan2(sen, cos) a partir de X y J;
  * chi^2 en las tres convenciones de la nota;
  * signo de X y de J en los extremos de los corchetes de maximal.txt y del TeX;
  * paso t -> t + 1e-8 y jacobiano 9x8 en (Au, Ad, phi1, phi2, t, c_nu, mL, mR) con valores singulares.
No es un cálculo de intervalos: es una evaluación de alta precisión con control de estabilidad.
Sin argumentos, o con la ruta de testigos.json si cambia el nombre de la carpeta. Solo lee ese archivo (huella SHA-256 comprobada). JSON por stdout, progreso por stderr.
"""
import hashlib
import json
import signal
import sys
import time
from pathlib import Path

from mpmath import mp

T0 = time.monotonic()
HERE = Path(__file__).resolve().parent
TESTIGOS = HERE.parent / 'data' / 'testigos.json'
SHA_TESTIGOS = '6401a4d42ab7653e7226686d15f4996839164b918f3168d02aab78713b002a40'
DPS, DPS_ALTA = 120, 160

Y_U = ('2.54e-6', '1.37e-3', '0.428')            # ec. (19) del artículo = UBF, CBF, TBF del programa
Y_D = ('6.56e-6', '1.24e-4', '5.7e-3')
Y_E = ('2.70341e-6', '5.70705e-4', '9.702e-3')
ORDEN = ('q12', 'q13', 'q23', 'dq', 's12', 's13', 's23', 'd21', 'd31')
ANGULOS_Q = ('q12', 'q13', 'q23', 'dq')
# (central, error superior, error inferior). Ángulos de quarks en grados. Ecs. (20)-(22) del artículo.
ARTICULO = {'q12': ('13.028', '0.034', '0.034'), 'q13': ('0.2408', '0.0074', '0.0074'),
            'q23': ('2.783', '0.034', '0.034'), 'dq': ('69.16', '3.09', '3.09'),
            's12': ('0.3036', '0.0064', '0.0064'), 's13': ('0.02249', '0.00057', '0.00057'),
            's23': ('0.470', '0.017', '0.014'), 'd21': ('7.388e-5', '0.078e-5', '0.078e-5'),
            'd31': ('2.509e-3', '0.027e-3', '0.025e-3')}
# Constantes del programa público so10_scan.py (radianes, errores simétricos).
PROGRAMA = {'q12': ('0.22739', '0.0006'), 'q13': ('0.004202', '0.00013'), 'q23': ('0.04858', '0.0006'),
            'dq': ('1.207', '0.054'), 's12': ('0.3036', '0.0064'), 's13': ('0.02249', '0.00057'),
            's23': ('0.47', '0.016'), 'd21': ('7.3879e-05', '7.83e-07'), 'd31': ('0.002509', '2.7e-05')}
# Valores publicados en intervalos.txt (mL inicial) para el cotejo.
ESPERADO = {
    'A': dict(b='-1.3880456526115', ce='-2.4967850337404', r1='0.016783426029897', r2='-0.67500985403091',
              r3='0.90107190524160', J='0.033626246711050', chi_articulo='0.71638004980512',
              chi_estrecho='0.75862447801726', chi_programa='0.72970153592282', d21='7.3938537119763e-5',
              d31='0.0025072265581544', s12='0.30530305871749', s23='0.47507247833601', s13='0.022367625522928',
              q12_grados='13.025117978115', q23_grados='2.7815630301007', q13_grados='0.24219241113989',
              dq_grados='67.074755728548', delta_grados='89.999990885366'),
    'B': dict(b='-1.3947785195621', ce='6.7991877040825', r1='0.016881863667034', r2='-0.67030060079687',
              r3='2.3130572644081', J='-0.033626045738885', chi_articulo='4.2113951918511',
              chi_estrecho='4.2122006182837', chi_programa='4.1876890622180', d21='7.3826682278769e-5',
              d31='0.0025108784517417', s12='0.30236608357160', s23='0.46678534975643', s13='0.022541074484890',
              q12_grados='13.036068946557', q23_grados='2.7805442276816', q13_grados='0.24071802815608',
              dq_grados='75.372587753557', delta_grados='269.99999026927')}
# Corchetes en mL (eV): puntos medios de maximal.txt y corchetes completos del TeX para A y B. Signos esperados de X.
CORCHETES = {
    'A': [('maximal.txt', '14.3270527774568673421031442823095931144282019127412338747',
           '14.3270527774568673421031442823095931144282019127423818184', (-1, 1)),
          ('TeX', '14.327052777456867342103144', '14.327052777456867342103145', (-1, 1))],
    'B': [('maximal.txt', '14.0153391049541359379019491910353841757795373478518085012',
           '14.0153391049541359379019491910353841757795373478529564449', (1, -1)),
          ('TeX', '14.015339104954135937901949', '14.015339104954135937901950', (1, -1))]}
SIGNO_J = {'A': 1, 'B': -1}
PASO_T = {'A': ('2.2872e-13', '-6.7674e-13')}   # TeX, sección 4, solo A
PARAMS = ('au', 'ad', 'phi1', 'phi2', 't', 'cn', 'ml', 'mr')


def log(msg):
    print(f'[{time.monotonic() - T0:6.1f} s] {msg}', file=sys.stderr, flush=True)


def exigir(ok, msg):
    if not ok:
        raise ValueError(msg)


def s(x, n=25):
    return mp.nstr(x, n)


def traza(m):
    return m[0, 0] + m[1, 1] + m[2, 2]


def parte(m, f):
    return mp.matrix([[f(m[i, j]) for j in range(3)] for i in range(3)])


def maxabs(m):
    return max(abs(m[i, j]) for i in range(3) for j in range(3))


def textura(y1, y2, y3, a, eta):
    arg = (a + eta * y1) * (a - eta * y2) * (y3 - a) / a
    exigir(arg > 0, 'A fuera del dominio de la textura')
    c, b = mp.sqrt(y1 * y2 * y3 / a), mp.sqrt(arg)
    return mp.matrix([[0, c, 0], [c, -eta * y1 + eta * y2 + y3 - a, b], [0, b, a]])


def fases(ru_m, rd_m, phi1, phi2, t):
    """Ec. (phase) de la nota: (Yu)_ij = u z, (Yd)_ij = d z e^{-i Delta}."""
    yu, yd = mp.matrix(3, 3), mp.matrix(3, 3)
    for i in range(3):
        yu[i, i], yd[i, i] = ru_m[i, i], rd_m[i, i]
    for i, j, delta in ((0, 1, phi1), (1, 2, phi2 - phi1)):
        u, d = ru_m[i, j], rd_m[i, j]
        w = u - t * d * mp.expj(delta)
        exigir(abs(w) > 0, 'denominador nulo en z')
        z = w / abs(w)
        yu[i, j], yd[i, j] = u * z, d * z * mp.expj(-delta)
        yu[j, i], yd[j, i] = mp.conj(yu[i, j]), mp.conj(yd[i, j])
    return yu, yd


def espectro(h):
    """Autovalores ascendentes, proyectores (Lagrange) y hueco relativo de una hermítica 3x3."""
    t1, t2, de = mp.re(traza(h)), mp.re(traza(h * h)), mp.re(mp.det(h))
    raices = mp.polyroots([1, -t1, (t1 * t1 - t2) / 2, -de], maxsteps=800, extraprec=2 * mp.prec)
    escala = max(abs(r) for r in raices)
    exigir(all(abs(mp.im(r)) <= mp.mpf(10) ** (30 - mp.dps) * escala for r in raices), 'autovalor no real')
    lam = sorted(mp.re(r) for r in raices)
    proy = []
    for i in range(3):
        p = mp.eye(3)
        for j in range(3):
            if j != i:
                p = p * (h - lam[j] * mp.eye(3)) * (1 / (lam[i] - lam[j]))
        proy.append(p)
    hueco = min(abs(lam[i] - lam[j]) for i in range(3) for j in range(i + 1, 3)) / escala
    return lam, proy, hueco


def mezcla(filas, columnas):
    """Invariantes de una matriz de mezcla dada por proyectores de filas y de columnas."""
    a2 = [[mp.re(traza(filas[a] * columnas[i])) for i in range(3)] for a in range(3)]
    p = a2[0][2]
    q, r = a2[0][1] / (1 - p), a2[1][2] / (1 - p)
    x = a2[1][0] - q * (1 - r) - (1 - q) * r * p
    k = 2 * mp.sqrt(p * q * (1 - q) * r * (1 - r))
    jj = mp.im(traza(filas[0] * columnas[0] * filas[1] * columnas[1]))
    cosd, send = x / k, 2 * jj / ((1 - p) * k)
    unit = max(max(abs(sum(a2[a]) - 1) for a in range(3)), max(abs(sum(a2[a][i] for a in range(3)) - 1) for i in range(3)))
    return dict(p=p, q=q, r=r, X=x, K=k, J=jj, delta=mp.atan2(send, cosd), circulo=cosd ** 2 + send ** 2 - 1, unitariedad=unit)


def pol_suma(*ps):
    n = max(len(p) for p in ps)
    return [sum((p[k] if k < len(p) else 0) for p in ps) for k in range(n)]


def pol_mult(a, b):
    out = [mp.mpf(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def pol_eval(a, x):
    return sum(c * x ** k for k, c in enumerate(a))


def ramas_cargadas(yu, yd, ell):
    """Ec. (cubic) de la nota: raíces reales en b de la condición de determinante."""
    u, d, w = parte(yu, mp.re), parte(yd, mp.re), parte(yd, mp.im)
    s1, s2, s3 = sum(ell), sum(x * x for x in ell), ell[0] * ell[1] * ell[2]
    a = [s1 / traza(u), -traza(d) / traza(u)]
    v = [[pol_suma([c * u[i, j] for c in a], [0, d[i, j]]) for j in range(3)] for i in range(3)]
    nv = [mp.mpf(0)]
    for i in range(3):
        for j in range(3):
            nv = pol_suma(nv, pol_mult(v[i][j], v[i][j]))
    w2 = sum(w[i, j] ** 2 for i in range(3) for j in range(3))
    ce2 = [c / w2 for c in pol_suma([s2], [-c for c in nv])]
    f = pol_suma(pol_mult(v[2][2], pol_suma(pol_mult(v[0][1], v[0][1]), [c * w[0, 1] ** 2 for c in ce2])), [s3])
    exigir(len(f) == 4 and f[3] != 0, 'la ecuación no es cúbica')
    out = []
    for z in mp.polyroots(list(reversed(f)), maxsteps=800, extraprec=2 * mp.prec):
        if abs(mp.im(z)) <= mp.mpf(10) ** (40 - mp.dps) * (1 + abs(z)):
            b = mp.re(z)
            out.append(dict(b=b, a=pol_eval(a, b), ce2=pol_eval(ce2, b)))
    return out


def parametros(a):
    par = dict(au=mp.mpf(a['ru']) * mp.mpf(Y_U[2]), ad=mp.mpf(a['rd']) * mp.mpf(Y_D[2]), phi1=mp.mpf(a['alpha']),
               phi2=mp.mpf(a['beta']), t=mp.mpf(a['t']), cn=mp.mpf(a['cn']), ml=mp.mpf(a['ml']), mr=mp.mpf(a['mr']))
    signos = dict(eta_u=a['sign'][0], eta_d=a['sign'][1], zeta_d=a['sign'][2], eta_e=a['sign'][3])
    return par, signos, a['ce'], mp.mpf(a['b0'])


def cargados(eta_e, zeta_e):
    ye, ym, yt = (mp.mpf(x) for x in Y_E)
    return [zeta_e * (-eta_e * ye), zeta_e * eta_e * ym, zeta_e * yt]


def quarks(par, sg):
    ru_m = textura(*(mp.mpf(x) for x in Y_U), par['au'], sg['eta_u'])
    rd_m = textura(*(mp.mpf(x) for x in Y_D), par['ad'], sg['eta_d']) * sg['zeta_d']
    return fases(ru_m, rd_m, par['phi1'], par['phi2'], par['t'])


def chi2(obs):
    lado = estrecho = prog = mp.mpf(0)
    for k in ORDEN:
        x = mp.degrees(obs[k]) if k in ANGULOS_Q else obs[k]
        c, up, dn = (mp.mpf(v) for v in ARTICULO[k])
        lado += ((x - c) / (up if x > c else dn)) ** 2
        estrecho += ((x - c) / min(up, dn)) ** 2
        cp, sp = (mp.mpf(v) for v in PROGRAMA[k])
        prog += ((obs[k] - cp) / sp) ** 2
    return dict(articulo=lado, estrecho=estrecho, programa=prog)


def calcular(par, sg, yu, yd, ell, rama, signo_ce):
    b = rama['b']
    exigir(rama['ce2'] >= 0, 'c_e^2 negativo')
    r1, r2 = -rama['a'] / (b - 1), 1 + 4 / (b - 1)
    ce = signo_ce * mp.sqrt(rama['ce2'])
    u, d, w = parte(yu, mp.re), parte(yd, mp.re), parte(yd, mp.im)
    f_m = (u - d * (1 / r1)) * (1 / (r2 - 1))
    h_m = u - f_m * r2
    g_m = w * (1 / r1)
    r3, i = par['t'] * r1, mp.mpc(0, 1)
    ye = (h_m - f_m * 3 + g_m * (i * ce)) * r1
    yn = h_m - f_m * (3 * r2) + g_m * (i * par['cn'])
    mnu = f_m * par['ml'] - yn * mp.inverse(f_m) * yn.T * par['mr']   # ec. (6) del artículo
    lam_ye, _, _ = espectro(ye)
    lam_e, q_e, hueco_e = espectro(ye * ye.H)
    lam_n, p_n, hueco_n = espectro(mnu * mnu.H)
    lam_u, q_u, _ = espectro(yu * yu.H)
    lam_d, p_d, _ = espectro(yd * yd.H)
    lep, qk = mezcla(q_e, p_n), mezcla(q_u, p_d)
    obs = dict(q12=mp.asin(mp.sqrt(qk['q'])), q13=mp.asin(mp.sqrt(qk['p'])), q23=mp.asin(mp.sqrt(qk['r'])),
               dq=qk['delta'], s12=lep['q'], s13=lep['p'], s23=lep['r'], d21=lam_n[1] - lam_n[0], d31=lam_n[2] - lam_n[0])
    ell_ord = sorted(ell)
    ctrl = dict(
        reconstruye_Yd=maxabs((h_m + f_m + g_m * i) * r1 - yd) / maxabs(yd),
        reconstruye_Yu_con_r3=maxabs(h_m + f_m * r2 + g_m * (i * r3) - yu) / maxabs(yu),
        autovalores_con_signo_Ye=max(abs(lam_ye[k] - ell_ord[k]) / abs(ell_ord[k]) for k in range(3)),
        masas_quarks=max(max(abs(lam_u[k] / mp.mpf(Y_U[k]) ** 2 - 1), abs(lam_d[k] / mp.mpf(Y_D[k]) ** 2 - 1)) for k in range(3)),
        circulo_lep=lep['circulo'], circulo_quark=qk['circulo'], unitariedad=max(lep['unitariedad'], qk['unitariedad']))
    return dict(b=b, r1=r1, r2=r2, r3=r3, ce=ce, obs=obs, lep=lep, qk=qk, chi=chi2(obs),
                delta_grados=mp.degrees(lep['delta']) % 360, huecos=dict(cargados=hueco_e, neutrinos=hueco_n), ctrl=ctrl)


def evaluar(par, sg, zeta_e, b_ref, signo_ce):
    yu, yd = quarks(par, sg)
    ell = cargados(sg['eta_e'], zeta_e)
    ramas = ramas_cargadas(yu, yd, ell)
    exigir(len(ramas) > 0, 'sin raíz real')
    return calcular(par, sg, yu, yd, ell, min(ramas, key=lambda x: abs(x['b'] - b_ref)), signo_ce)


def todas_las_ramas(par, sg):
    yu, yd = quarks(par, sg)
    out = []
    for zeta_e in (1, -1):
        ell = cargados(sg['eta_e'], zeta_e)
        for rama in ramas_cargadas(yu, yd, ell):
            if rama['ce2'] < 0:
                out.append(dict(zeta_e=zeta_e, b=rama['b'], admisible=False))
                continue
            for signo_ce in (-1, 1):
                try:
                    e = calcular(par, sg, yu, yd, ell, rama, signo_ce)
                except Exception as exc:
                    out.append(dict(zeta_e=zeta_e, b=rama['b'], admisible=False, fallo=f'{type(exc).__name__}: {exc}'))
                    continue
                out.append(dict(zeta_e=zeta_e, b=e['b'], ce=e['ce'], admisible=True, chi_programa=e['chi']['programa'],
                                delta_grados=e['delta_grados']))
    return out


def cotejo(e, esperado):
    calc = dict(b=e['b'], ce=e['ce'], r1=e['r1'], r2=e['r2'], r3=e['r3'], J=e['lep']['J'],
                chi_articulo=e['chi']['articulo'], chi_estrecho=e['chi']['estrecho'], chi_programa=e['chi']['programa'],
                d21=e['obs']['d21'], d31=e['obs']['d31'], s12=e['obs']['s12'], s23=e['obs']['s23'], s13=e['obs']['s13'],
                q12_grados=mp.degrees(e['obs']['q12']), q23_grados=mp.degrees(e['obs']['q23']),
                q13_grados=mp.degrees(e['obs']['q13']), dq_grados=mp.degrees(e['obs']['dq']), delta_grados=e['delta_grados'])
    out = {}
    for k, v in esperado.items():
        ref = mp.mpf(v)
        dev = abs(calc[k] - ref) / (1 if k == 'delta_grados' else abs(ref))
        out[k] = dict(calculado=s(calc[k], 18), publicado=v, desviacion=s(dev, 3), pasa=bool(dev <= mp.mpf('1e-10')))
    return out


def jacobiano(par, sg, zeta_e, b_ref, signo_ce, base):
    filas = []
    for k in PARAMS:
        h = mp.mpf('1e-30') * max(1, abs(par[k]))
        mas, menos = dict(par), dict(par)
        mas[k] += h
        menos[k] -= h
        om = evaluar(mas, sg, zeta_e, base['b'], signo_ce)['obs']
        on = evaluar(menos, sg, zeta_e, base['b'], signo_ce)['obs']
        filas.append([(om[o] - on[o]) / (2 * h) * abs(par[k]) / mp.mpf(PROGRAMA[o][1]) for o in ORDEN])
    jac = mp.matrix([[filas[c][o] for c in range(8)] for o in range(9)])          # 9 x 8, normalizado
    sin_t = mp.matrix([[filas[c][o] for c in range(8) if PARAMS[c] != 't'] for o in range(9)])
    sv8 = sorted((x for x in mp.svd_r(jac, compute_uv=False)), reverse=True)
    sv7 = sorted((x for x in mp.svd_r(sin_t, compute_uv=False)), reverse=True)
    col_t = filas[PARAMS.index('t')]
    return dict(valores_singulares_9x8=[s(x, 8) for x in sv8], valores_singulares_9x7_sin_t=[s(x, 8) for x in sv7],
                cociente_min_max_9x8=s(sv8[-1] / sv8[0], 6),
                derivada_t_quarks_max=s(max(abs(col_t[o]) for o in range(4)), 3),
                derivada_t_leptones=[s(col_t[o], 8) for o in range(4, 9)])


def caso(nombre, a):
    log(f'{nombre}: ramas de la cúbica')
    par, sg, signo_ce, b0 = parametros(a)
    ramas = todas_las_ramas(par, sg)
    elegible = [r for r in ramas if r['admisible'] and r['ce'] * signo_ce > 0]
    sel = min(elegible, key=lambda r: abs(r['b'] - b0))
    exigir(abs(sel['b'] - b0) < mp.mpf('1e-9'), 'la rama de testigos no aparece')
    zeta_e = sel['zeta_e']
    minimo = min(r['chi_programa'] for r in ramas if r['admisible'])
    log(f'{nombre}: punto inicial')
    e = evaluar(par, sg, zeta_e, b0, signo_ce)
    out = dict(signos=dict(sg, zeta_e=zeta_e, signo_ce=signo_ce, sign_testigos=a['sign']),
               ramas=[{k: (s(v, 12) if not isinstance(v, (bool, int, str)) else v) for k, v in r.items()} for r in ramas],
               elegida_es_la_de_menor_chi_programa=bool(sel['chi_programa'] == minimo),
               inicial=dict(delta_grados=s(e['delta_grados'], 20), X=s(e['lep']['X'], 12), J=s(e['lep']['J'], 15),
                            chi={k: s(v, 15) for k, v in e['chi'].items()},
                            controles={k: s(v, 3) for k, v in e['ctrl'].items()},
                            huecos={k: s(v, 6) for k, v in e['huecos'].items()}),
               cotejo_intervalos_txt=cotejo(e, ESPERADO[nombre]))
    log(f'{nombre}: corchetes a {DPS} y {DPS_ALTA} cifras')
    corch = []
    for origen, lo, hi, signos_x in CORCHETES[nombre]:
        fila = dict(origen=origen, extremos=[lo, hi], signos_esperados=list(signos_x))
        valores = {}
        for dps in (DPS, DPS_ALTA):
            with mp.workdps(dps):
                p2, sg2, sce2, _ = parametros(a)
                vals = []
                for m in (lo, hi):
                    p2['ml'] = mp.mpf(m)
                    vals.append(evaluar(p2, sg2, zeta_e, b0, sce2))
                valores[dps] = [(v['lep']['X'], v['lep']['J'], v['chi']['estrecho'], v['huecos']) for v in vals]
        x_bajo = valores[DPS]
        x_alto = valores[DPS_ALTA]
        fila['X'] = [s(v[0], 8) for v in x_bajo]
        fila['J'] = [s(v[1], 12) for v in x_bajo]
        fila['chi_estrecho'] = [s(v[2], 15) for v in x_bajo]
        fila['hueco_min'] = s(min(min(v[3].values()) for v in x_bajo), 6)
        fila['estabilidad_X_120_160'] = s(max(abs(x_bajo[k][0] - x_alto[k][0]) for k in range(2)), 3)
        fila['signos_X'] = [int(mp.sign(v[0])) for v in x_bajo]
        fila['pasa'] = bool(tuple(fila['signos_X']) == signos_x
                            and tuple(int(mp.sign(v[0])) for v in x_alto) == signos_x
                            and all(int(mp.sign(v[1])) == SIGNO_J[nombre] for v in x_bajo + x_alto)
                            and all(abs(x_bajo[k][0] - x_alto[k][0]) < abs(x_bajo[k][0]) * mp.mpf('1e-20') for k in range(2)))
        corch.append(fila)
    out['corchetes'] = corch
    log(f'{nombre}: paso en t')
    p3 = dict(par)
    p3['t'] = par['t'] + mp.mpf('1e-8')
    e3 = evaluar(p3, sg, zeta_e, e['b'], signo_ce)
    paso = dict(d_d21=s(e3['obs']['d21'] - e['obs']['d21'], 8), d_d31=s(e3['obs']['d31'] - e['obs']['d31'], 8),
                cambio_max_quarks=s(max(abs(e3['obs'][k] - e['obs'][k]) for k in ANGULOS_Q), 3),
                d_b=s(e3['b'] - e['b'], 8))
    if nombre in PASO_T:
        ref = [mp.mpf(x) for x in PASO_T[nombre]]
        got = [e3['obs']['d21'] - e['obs']['d21'], e3['obs']['d31'] - e['obs']['d31']]
        paso['TeX'] = list(PASO_T[nombre])
        paso['pasa_5_cifras'] = bool(all(abs(g / r - 1) < mp.mpf('5e-5') for g, r in zip(got, ref)))
    out['paso_t'] = paso
    log(f'{nombre}: jacobiano 9x8')
    out['jacobiano'] = jacobiano(par, sg, zeta_e, b0, signo_ce, e)
    return out


def principal():
    mp.dps = DPS
    salida = dict(programa='control_independiente_A_B_mpmath.py', dps=[DPS, DPS_ALTA], terminado=False)
    try:
        exigir(len(sys.argv) in (1, 2), 'cero argumentos o la ruta de testigos.json')
        ruta = Path(sys.argv[1]) if len(sys.argv) == 2 else TESTIGOS
        salida['testigos'] = str(ruta)
        datos = ruta.read_bytes()
        exigir(hashlib.sha256(datos).hexdigest() == SHA_TESTIGOS, 'huella de testigos.json')
        testigos = json.loads(datos)
        salida['casos'] = {n: caso(n, testigos[n]) for n in ('A', 'B')}
        c = salida['casos']
        salida['resumen'] = dict(
            cotejo_intervalos_txt={n: all(v['pasa'] for v in c[n]['cotejo_intervalos_txt'].values()) for n in c},
            corchetes={n: all(f['pasa'] for f in c[n]['corchetes']) for n in c},
            paso_t_A=c['A']['paso_t'].get('pasa_5_cifras'))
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
