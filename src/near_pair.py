"""One joint diagnostic from the two fixed profile records.

Do two sets of eight inputs get close to the same nine observables if
the seven central values are released? There is no claim of exact equality
or exclusion in this floating-point test.
"""
import hashlib
import json
from pathlib import Path
import math
import signal
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = '330152e0fc526c70e171044ea456562afc02d9fe687161911d7d41cc5e830f07'
DATA = '88c387b832b74fd1ff74c8bc16431821b302500226efe8d8ec71499ed975b111'
if hashlib.sha256((HERE/'sign_limits.py').read_bytes()).hexdigest()!=BASE:
    raise RuntimeError('sign_limits version')
import sign_limits as a
from sign_limits import np, check
check(Path(a.__file__).resolve()==HERE/'sign_limits.py','location')
IDS = ('1-28-14','1-14-4')


def measure(row,x,details):
    p = a.P.vector(x,(1.,1.))
    ctx = a.S.build_context(p)
    branch = dict(b=row['testigo']['b0'],zeta_e=-1,ce_pos=True)
    root = a.P.elegir(a.P.raices(ctx),branch)
    if root is None or abs(root[2])>=100.:
        raise ValueError('lost charged solution')
    m = a.P.medir(ctx,root)
    y = m['tirones']
    if not (np.all(np.isfinite(y)) and m['cargadas']<1.e-7):
        raise ValueError('invalid evaluation')
    if not details:
        return y
    check(a.P.dentro_tabla_I_abierta(p[:8]) and a.P.dentro(p[:8],a.P.GLOBAL_PROGRAMA),'box')
    check(row['testigo']['alpha']*p[2]>0 and 0<abs(p[2])<math.pi and 0<abs(p[3])<math.pi,'phase')
    alt,gaps,err,mee,mass,*rest = a.shape(ctx,root,'mixed')
    np.testing.assert_allclose(np.r_[alt,(gaps-a.D)/a.ERR],y,atol=1.e-7,rtol=1.e-7)
    np.testing.assert_allclose([mee*1000.,mass[0]*1000.,y@y],[m['mbb_meV'],m['m1_meV'],m['chi']],
                               atol=1.e-8,rtol=1.e-8)
    check(abs(ctx.yd[0,1].imag)>0,'phase inversion')
    t = float(ctx.yu[0,1].imag/ctx.yd[0,1].imag)
    m['tirones'] = y.tolist()
    return dict(id=row['id'],p=p,t=t,root=[float(r) for r in root],**m)


def main():
    np.seterr(divide='raise',invalid='raise',over='raise')
    check(len(sys.argv)==2,'data file')
    raw = Path(sys.argv[1]).read_bytes()
    check(hashlib.sha256(raw).hexdigest()==DATA,'profile')
    a.load()
    candidates = [json.loads(l) for l in raw.splitlines()]
    pair = []
    for key in IDS:
        row, = [v for v in candidates if v['id']==key]
        check(row['testigo']['sign']==[1,1,-1,-1,-1] and row['testigo']['ce']==1,'signs')
        pair.append(row)
    x = np.concatenate([a.P.x_de_p(v['p']) for v in pair])
    def records(z):
        ms = [measure(pair[0],z[:8],True),measure(pair[1],z[8:],True)]
        dist = np.subtract(*[m['tirones'] for m in ms])
        return dict(records=ms,max_gap=float(max(abs(dist))),l2_gap=float(np.linalg.norm(dist)))
    init = records(x)
    for row,rec in zip(pair,init['records']):
        np.testing.assert_allclose(row['obs'],rec['obs'],rtol=1.e-7,atol=1.e-14)
        check(abs(rec['chi']-row['chi'])<1.e-7,'starting chi')
    lo = [.08,.0008,-math.pi,-math.pi,.0002,-1.999999,12.,.4]*2
    hi = [.427999,.0056999,math.pi,math.pi,math.pi-.0002,math.log10(14.999999),35.,1.7]*2
    lo[2] = .0002
    hi[10] = -.0002
    calls = lost = 0
    def objective(z,w):
        nonlocal calls,lost
        calls += 1
        try:
            u = measure(pair[0],z[:8],False)
            v = measure(pair[1],z[8:],False)
            return np.r_[.5*(u+v),w*(u-v)]
        except a.FAIL:
            lost += 1
            return np.full(18,1.e9)
    steps = []
    for w in (2.,30.,1000.,1.e5):
        fit = a.least_squares(objective,x,args=(w,),bounds=(lo,hi),x_scale='jac',
                              max_nfev=135,ftol=1.e-11,xtol=1.e-11,gtol=1.e-11)
        x = fit.x
        rec = records(x)
        steps.append(dict(weight=w,status=int(fit.status),nfev=int(fit.nfev),
                          active=fit.active_mask.tolist(),**rec))
        if max(max(m['chi'],m['chi_articulo']) for m in rec['records'])>=10.:
            break
    return dict(control=True,initial=init,steps=steps,calls=calls,lost=lost)


if __name__=='__main__':
    signal.alarm(80)
    start = time.monotonic()
    try:
        out = main()
    except Exception:
        import traceback
        out = dict(control=False,error=traceback.format_exc())
    out.update(seconds=time.monotonic()-start,data=DATA,base=BASE)
    print(json.dumps(out,indent=1,allow_nan=False))
