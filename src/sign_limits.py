"""Small, reproducible pilot for eta_e=+1 and the two pure light-matrix limits.
Use installed numpy/scipy. Inputs under the unification project, no writes by this script.
All fitted scores are upper bounds from individual vectors, never global exclusions.
"""
import os
for key in ('OPENBLAS_NUM_THREADS', 'OMP_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[key] = '1'
import hashlib
import importlib.util
import json
import math
from pathlib import Path
import signal
import sys
import time
from collections import Counter
import numpy as np
from scipy.optimize import least_squares

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROFILE = ROOT / 'Claude/nota_UTZT_20261214/perfil_de_fase_y_mbb_v2.py'
P_SHA = '4bb228ecb904339e14e8cc11977e50cfa0e1a71adddfc92e4b266b22b12fd89c'
SEEDS = HERE / 'referencia/semillas_quark.json'
Q_SHA = '823b2e9c40e908652028998402ed03f5c5df2fbf81a3c9860c3eadb2b833d33a'
COUNTS = Counter()
D = np.array([7.3879e-5, 2.509e-3])
ERR = np.array([7.83e-7, 2.7e-5])
LIM = (.1, 100.)  # eV. In a pure limit these bounds refer only to the nonzero term.
BAD = np.full(9, 1.e6)
FAIL = (ArithmeticError, ValueError, np.linalg.LinAlgError)
START = time.monotonic()


def check(ok, where):
    if not ok:
        raise RuntimeError(where)


def load():
    global P, S
    check(hashlib.sha256(PROFILE.read_bytes()).hexdigest() == P_SHA, 'profile version')
    check(hashlib.sha256(SEEDS.read_bytes()).hexdigest() == Q_SHA, 'quark seeds')
    spec = importlib.util.spec_from_file_location('paired_profile', PROFILE)
    P = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = P
    spec.loader.exec_module(P)
    P.cargar()  # checks the published code, mm table and witness digests
    S = P.SO
    check([S.DELTA_MS_21, S.DELTA_MS_31] == D.tolist(), 'mass targets')
    check([S.DELTA_MS_21_ER, S.DELTA_MS_31_ER] == ERR.tolist(), 'mass errors')
    return json.loads(SEEDS.read_text())


def best_scale(gaps, l, r):
    # Minimize both mass pulls exactly at fixed shape, first freely, then on the box.
    # An open endpoint is displaced slightly inward for reported witnesses.
    a = gaps / ERR
    z = float((a @ (D / ERR)) / (a @ a))
    lo = max(LIM[0] / v for v in (l, r) if v > 0)
    hi = min(LIM[1] / v for v in (l, r) if v > 0)
    if not (0 < z < math.inf and lo < hi):
        raise ValueError('invalid scale')
    free = math.sqrt(z)
    scale = min(max(free, lo + 1.e-10 * (hi-lo)), hi - 1.e-10 * (hi-lo))
    return scale, free


def context(x, signs, kind):
    # angles in radians, natural logs. phi_d is the public coordinate.
    cv = 1. if kind == 'II' else math.exp(x[5])
    l = 0. if kind == 'I' else (1. if kind == 'II' else math.exp(x[6]))
    r = 0. if kind == 'II' else 1.
    p = [*map(float, x[:5]), cv, l, r, *signs, -1]
    return S.build_context(p), p


def shape(ctx, root, kind):
    r1, r2, ce, ze, b = root
    U, T, W = ctx.yu.real, ctx.yd.real, ctx.yd.imag
    f = (U - T/r1) / (r2-1.)
    e = T - 4.*r1*f + 1j*ce*W
    charged, evec = np.linalg.eigh(e)
    target = np.sort(ze*np.array([-ctx.eta_e*S.EBF, ctx.eta_e*S.MUBF, S.TAUBF]))
    error = float(np.max(np.abs(charged / target - 1.)))
    if not error < 1.e-7:
        raise ValueError('charged spectrum')
    E = evec[:, np.argsort(abs(charged))]
    mu = ctx.m_l*f
    if kind != 'II':
        y = T/r1 - (1.+3.*r2)*f + 1j*ctx.cv*W/r1
        mu = mu - ctx.m_r * y @ np.linalg.solve(f, y.T)
    # SVD of M, not the public eigensolver of M M^dagger. Column phases drop out.
    V, masses, _ = np.linalg.svd(mu)
    pmns = E.conj().T @ V[:, ::-1]
    mass = masses[::-1]
    gaps = mass[1:]**2 - mass[0]**2
    if not 0 < gaps[0] < gaps[1]:
        raise ValueError('degenerate spectrum')
    prob = np.abs(pmns)**2
    s13 = prob[0, 2]
    s12 = prob[0, 1] / (1.-s13)
    s23 = prob[1, 2] / (1.-s13)
    qpulls, qang = P.tirones_quark(ctx)
    first = np.array([*qpulls, (s12-S.V_THETA_12)/S.V_THETA_12_ER,
                      (s13-S.V_THETA_13)/S.V_THETA_13_ER, (s23-S.V_THETA_23)/S.V_THETA_23_ER])
    mee = float(abs((E.conj().T @ mu @ E.conj())[0, 0]))
    return first, gaps, error, mee, mass, f, mu, qang, (s12,s13,s23)


def score(ctx, p, sol, kind, details):
    first, gaps, error, mee, mass, f, mu, qang, angles = shape(ctx, sol, kind)
    scale, free = best_scale(gaps, ctx.m_l, ctx.m_r)
    residual = np.r_[first, (scale**2*gaps-D)/ERR]
    if not np.all(np.isfinite(residual)):
        raise ValueError('nonfinite')
    if not details:
        return residual
    r1,r2,ce,ze,b = sol
    pp = list(p)
    pp[2:4] = [math.remainder(a, math.tau) for a in pp[2:4]]
    pp[6],pp[7] = scale*ctx.m_l, scale*ctx.m_r
    obs = [*map(math.degrees, qang), *angles, *(scale**2*gaps)]
    lateral = sum(((v-v0)/(up if v>v0 else down))**2 for v,(v0,up,down) in zip(obs,P.ARTICULO))
    free_chi = first@first + np.sum(((free**2*gaps-D)/ERR)**2)
    chi = float(residual@residual)
    check(free_chi <= chi + 2.e-8*max(1.,chi), 'scale minimization')
    ratio = gaps[0]/gaps[1]
    min_cost = (D[0]-ratio*D[1])**2 / (ERR[0]**2+ratio**2*ERR[1]**2)
    np.testing.assert_allclose(free_chi,first@first+min_cost,atol=1.e-9,rtol=1.e-10)
    # Matrix consistency at unit scale, including both pure limits.
    y = ctx.yd.real/r1 - (1.+3.*r2)*f + 1j*ctx.cv*ctx.yd.imag/r1
    if f[0,1] != 0 and f[2,2] != 0:
        expect = [ctx.m_l*f[i,j] - ctx.m_r*abs(y[i,j])**2/f[i,j] for i,j in [(0,1),(2,2)]]
        np.testing.assert_allclose([mu[0,1],mu[2,2]],expect,rtol=1.e-7,atol=1.e-11*mass[-1])
    check(abs(np.prod(mass)-abs(mu[0,1])**2*abs(mu[2,2])) < 2.e-8*mass[-1]**3, 'det')
    return dict(kind=kind, p=pp, solution=[r1,r2,ce,ze,b], chi=chi, lateral=float(lateral),
                pulls=residual.tolist(), obs=list(map(float,obs)), charged_error=error,
                scale_free=free, chi_free=float(free_chi), free_ml_mr=[free*ctx.m_l,free*ctx.m_r],
                mbb_meV=1000.*scale*mee, masses_meV=(1000.*scale*mass).tolist(),
                in_table=bool(kind=='mixed' and P.dentro_tabla_I_abierta(pp[:8])
                              and all(v % math.tau != 0. for v in pp[2:4])),
                in_code_box=bool(kind=='mixed' and P.dentro(pp[:8],P.GLOBAL_PROGRAMA)),
                generator_signs=bool(pp[10:]==[-1,-1]),
                ce_cut=bool(abs(ce)<100.), cond_F=float(np.linalg.cond(f)) if kind!='II' else None)


def crosscheck(rec):
    # For type II, the public light evaluator at m_R=0 can still require inv(F).
    # Never call its heavy-mass routine at m_R=0.
    ctx = S.build_context(rec['p'])
    ev = S.evaluate_solution(ctx, rec['solution'][:3])
    np.testing.assert_allclose(ev.chi_total, rec['chi'], atol=1.e-6, rtol=2.e-7)
    np.testing.assert_allclose(1.e6*ev.masses[::-1],np.square(rec['masses_meV']),atol=1.e-7,rtol=2.e-7)
    if rec['kind'] != 'II':
        phy = S.phy_from_evaluation(ev)
        np.testing.assert_allclose(1000.*phy[2],rec['mbb_meV'],atol=1.e-6,rtol=1.e-6)
        rec['delta'] = float(phy[6])
        check(math.isfinite(rec['delta']), 'nonfinite phase')
    rec['public_chi'] = float(ev.chi_total)


def test():
    out = {}
    for key,ref in [('A',0.7297015359213295),('B',4.18768906221436)]:
        p = P.vector_de_testigo(P.TESTIGOS[key])
        ctx = S.build_context(p)
        sol = min(P.raices(ctx),key=lambda q:S.evaluate_solution(ctx,q[:3]).chi_total)
        first,gaps,*_ = shape(ctx,sol,'mixed')
        direct = float(first@first+np.sum(((gaps-D)/ERR)**2))
        check(abs(direct-ref)<1.e-7, 'unscaled '+key)
        one = {}
        for kind in ('mixed','I','II'):
            x = [*p[:5], math.log(p[5]), math.log(p[6]/p[7])]
            c,u = context(x,p[8:11],kind)
            rec = score(c,u,sol,kind,True)
            crosscheck(rec)
            if kind=='mixed':
                check(rec['chi'] <= ref+1.e-7, 'profile '+key)
            one[kind] = rec
        out[key] = dict(direct=direct,profile=one)
    return out


def bounds(kind):
    lo = [S.TBF*1.e-4, S.BBF*1.e-4, -math.tau, -math.tau, 1.e-7]
    hi = [S.TBF*(1.-1.e-8), S.BBF*(1.-1.e-8), math.tau, math.tau, math.pi-1.e-7]
    if kind != 'II':
        lo.append(math.log(.0100001))
        hi.append(math.log(14.999999))
    if kind == 'mixed':
        lo.append(math.log(.0010001))
        hi.append(math.log(999.99))
    return np.array(lo), np.array(hi)


def seed_scan(q, signs, kind):
    ru, rd, alpha, beta = q
    best, count = None, 0
    base = [ru*S.TBF, rd*S.BBF, math.remainder(alpha,math.tau), math.remainder(beta,math.tau)]
    for pd in (.015, .038, .15, .65, 1.5, math.pi-.15, math.pi-.038, math.pi-.015):
        start = base + [pd]
        try:
            ctx, _ = context(start+[0.,0.],signs,kind)
            roots = P.raices(ctx)  # independent of cnu and both light coefficients
        except FAIL:
            COUNTS['seed_context_failure'] += 1
            continue
        COUNTS['seed_shapes'] += 1
        if not roots:
            COUNTS['seed_no_root'] += 1
            continue
        for cv in ((1.,) if kind == 'II' else (.02,.084,1.,7.)):
            for ratio in ((.05,1.,25.,100.) if kind == 'mixed' else (1.,)):
                x = (start + [math.log(cv), math.log(ratio)])[:len(bounds(kind)[0])]
                c,p = context(x,signs,kind)
                for root in roots:
                    COUNTS['seed_trials'] += 1
                    try:
                        y = score(c,p,root,kind,False)
                        v = float(y@y)
                        if not math.isfinite(v):
                            raise ValueError('overflow')
                    except FAIL:
                        COUNTS['seed_invalid'] += 1
                        continue
                    count += 1
                    if best is None or v < best[0]:
                        best = v,x,root
    return best, count


def fit(index, seed, ee, kind):
    eu, ed, q = seed
    signs = [eu,ed,ee]
    best, n = seed_scan(q,signs,kind)
    row = dict(index=index, signs=signs, kind=kind, valid_starts=n)
    if best is None:
        return row
    v0,x0,root = best
    branch = dict(zeta_e=root[3], ce_pos=root[2]>0, b=root[4])
    history = [(v0,x0,root)]

    def fun(x):
        COUNTS['fit_calls'] += 1
        try:
            c,p = context(x,signs,kind)
            sol = P.elegir(P.raices(c),branch)
            if sol is None:
                COUNTS['fit_lost_branch'] += 1
                return BAD
            y = score(c,p,sol,kind,False)
            v = float(y@y)
            if v < history[-1][0]:
                history.append((v,x.tolist(),sol))
            return y
        except FAIL:
            COUNTS['fit_invalid'] += 1
            return BAD
    try:
        # Keep the best actual trial, including finite-difference evaluations.
        opt = least_squares(fun,x0,bounds=bounds(kind),x_scale='jac',max_nfev=75)
        row.update(nfev=int(opt.nfev), status=int(opt.status))
    except FAIL as ex:
        COUNTS['fit_error'] += 1
        row.update(fit_error=str(ex))
    v,x,sol = history[-1]
    ctx,p = context(x,signs,kind)
    rec = score(ctx,p,sol,kind,True)
    check(abs(rec['chi']-v) < 1.e-7*max(1.,v), 'replay')
    crosscheck(rec)
    row.update(initial_chi=v0, initial_x=x0, initial_root=root, best=rec)
    return row


def main():
    np.seterr(divide='raise',invalid='raise',over='raise')
    seeds = load()
    check(len(seeds)==8, 'seeds')
    controls = test()
    results = []
    for kind,ee in [('mixed',-1),('mixed',1),('I',-1),('I',1),('II',-1),('II',1)]:
        group = [fit(i,q,ee,kind) for i,q in enumerate(seeds)]
        results.extend(group)
        vals = [x['best']['chi'] for x in group if 'best' in x]
        print(kind,ee,len(vals),min(vals,default=None),round(time.monotonic()-START,2),
              file=sys.stderr,flush=True)
    data = dict(controls=controls,rows=results,counts=dict(COUNTS),seconds=time.monotonic()-START,
                seed_sha256=Q_SHA,profile_sha256=P_SHA,
                limits_eV=LIM, interpretation='individual upper bounds only')
    print(json.dumps(data,allow_nan=False,indent=1))


if __name__ == '__main__':
    signal.alarm(165)
    main()
