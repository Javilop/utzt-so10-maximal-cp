"""One limited replay from the best archived vectors, after exact charged-root recovery."""
import hashlib
from pathlib import Path
import sys
import time
import json
import signal
import traceback

HERE = Path(__file__).resolve().parent
SOURCES = ['c0960c2ea7bee40c7726667e06571f58a0589bd49c499699dd5ef9dee20c5a64',
           '4b1853280f47eeeab8ae50edafb837c033048c7a96572fa79a4db9e1211a7cee',
           '36d9e2eb6198c58f3223ee9face5dafb0ebf20f8f35044ca502993e2a07d5fbf']
BASE = '330152e0fc526c70e171044ea456562afc02d9fe687161911d7d41cc5e830f07'
if hashlib.sha256((HERE/'sign_limits.py').read_bytes()).hexdigest()!=BASE:
    raise RuntimeError('sign_limits version')
import sign_limits as a
from sign_limits import np, math
a.check(Path(a.__file__).resolve()==HERE/'sign_limits.py','location')


def trial(item,kind):
    eu,ed,zd,ee,ze = item['sign']
    u,d,alpha,beta,b,ce,ll,lr,lc,t = item['x']
    a.check(zd==1 and ze in (-1,1) and ce!=0,'signs')
    saved = dict(ru=u,rd=d,alpha=alpha,beta=beta,cn=math.exp(lc),ml=math.exp(ll),mr=math.exp(lr),
                 t=t,sign=item['sign'])
    p = a.P.vector_de_testigo(saved)
    # P uses xi_d = -1, so zeta_e is reversed but b and ce are unchanged.
    signs = p[8:11]
    branch = dict(zeta_e=-ze,ce_pos=ce>0,b=b)
    x0 = [*p[:5],lc,ll-lr][:len(a.bounds(kind)[0])]
    lo,hi = a.bounds(kind)
    a.check(np.linalg.norm(x0-np.clip(x0,lo,hi))<1.e-7,'anchor outside box')
    x0 = np.clip(x0,lo,hi)
    chosen = []
    calls = lost = 0

    def residual(x):
        nonlocal calls,lost
        calls += 1
        try:
            ctx,vec = a.context(x,signs,kind)
            sol = a.P.elegir(a.P.raices(ctx),branch)
            if sol is None:
                raise ValueError('no charged root')
            y = a.score(ctx,vec,sol,kind,False)
            v = float(y@y)
            if not chosen or v<chosen[-1][0]:
                chosen.append((v,x.tolist(),sol))
            return y
        except a.FAIL:
            lost += 1
            return a.BAD
    residual(x0)
    a.check(bool(chosen),'no valid start')
    v0,_,s0 = chosen[0]
    ctx,vec = a.context(x0,signs,kind)
    first = a.score(ctx,vec,s0,kind,True)
    a.crosscheck(first)
    fit = a.least_squares(residual,x0,bounds=(lo,hi),x_scale='jac',max_nfev=240,
                          ftol=1.e-11,xtol=1.e-11,gtol=1.e-11)
    v,x,sol = chosen[-1]
    ctx,vec = a.context(x,signs,kind)
    best = a.score(ctx,vec,sol,kind,True)
    a.crosscheck(best)
    a.check(abs(v-best['chi'])<1.e-7*max(1.,v) and v<=v0,'score')
    return dict(reference_chi_sided=item['chi'],initial=first,best=best,db=s0[4]-b,dce=s0[2]-ce,
                steps=int(fit.nfev),status=int(fit.status),calls=calls,lost=lost)


def main():
    np.seterr(divide='raise',invalid='raise',over='raise')
    a.load()
    controls = a.test()
    results,errors = {},{}
    for k,digest in enumerate(SOURCES):
        raw = (HERE/'referencia'/('extra%d.jsonl'%k)).read_bytes()
        a.check(hashlib.sha256(raw).hexdigest()==digest,'data')
        item = min(map(json.loads,raw.splitlines()),key=lambda row:row['chi'])
        key = ('control','I','positive')[k]
        try:
            result = trial(item,'I' if k==1 else 'mixed')
            results[key] = result
            if k in (0,1):
                a.check(abs(result['db'])<1.e-5 and abs(result['dce'])<.01,'charged branch')
                a.check(result['initial']['lateral']<(.1 if k==0 else 22.),'weak seed recovery')
        except (ArithmeticError,RuntimeError,ValueError,np.linalg.LinAlgError,AssertionError):
            errors[key] = traceback.format_exc()
            if k==0:
                break
        print(key,round(time.monotonic()-a.START,2),file=sys.stderr,flush=True)
    print(json.dumps(dict(results=results,errors=errors,control=not errors,checks=controls,
                          seconds=time.monotonic()-a.START,base=BASE,sources=SOURCES),
                     indent=1,allow_nan=False))


if __name__=='__main__':
    signal.alarm(60)
    main()
