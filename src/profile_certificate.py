"""Outward enclosures for selected profile targets (Python standard library).
Input decimal strings are treated exactly. Reuse certificate.py without changing
its files, observables or pi enclosure. No minimization or global exclusions.
"""
import hashlib
import json
from pathlib import Path
import signal
import sys
import time

HERE = Path(__file__).resolve().parent
BASE = 'bbbec2031ed1260cc75fd62c896b4a9de4425538022a9e0bcf9574de46b26eb0'
DATA = '88c387b832b74fd1ff74c8bc16431821b302500226efe8d8ec71499ed975b111'
IDS = '1-8-5 2-19-0 1-25-3 1-28-14 1-44-3 1-50-0 1-53-5 2-54-0 1-90-8 1-92-8 1-93-8 1-96-3 1-138-9 1-139-9 1-140-9 1-154-13 1-156-13 1-166-5 1-168-14 1-173-6 1-210-8'.split()
assertion = hashlib.sha256((HERE/'certificate.py').read_bytes()).hexdigest()
if assertion != BASE:
    raise RuntimeError('certificate version')
import certificate as c
if Path(c.__file__).resolve() != HERE/'certificate.py':
    raise RuntimeError('certificate location')
from certificate import (S, I, r, check, hull, ix, template, phase, mat,
                         lepton_matrices, columns, mul, adj, bisect, mix, tr)


def quarks(p,eta,ed,cast=r,exp=phase):
    u,d,alpha,beta,t = p[:5]
    U,du = template(list(map(cast,('0.00000254','0.00137','0.428'))),u,eta)
    D,dd = template(list(map(cast,('0.00000656','0.000124','0.0057'))),d,ed)
    W = mat(lambda i,j:cast(0))
    for i,angle in enumerate([alpha,beta-alpha]):
        j = i+1
        e = exp(angle)
        z = e*(-t*D[i][j])+U[i][j]
        z = z*(1/z.sq().sqrt())
        v = z*e.bar()*D[i][j]
        W[i][j],W[j][i] = v.y,-v.y
        D[i][j] = D[j][i] = v.x
        U[i][j] = U[j][i] = z.x*U[i][j]
    de = list(map(cast,('0.00000270341','-0.000570705','0.0097020')))
    return U,D,W,du,dd,de


def solve(q,b0,sign):
    U,D,W,du,dd,de = q
    l,h = b0-r('0.0000001'),b0+r('0.0000001')
    def coeff(V):
        return (sum(x*x for x in de)-c.dot(V,V))/c.dot(W,W)
    def f(b):
        a,V = c.charged(q,b)
        return V[2][2]*(V[0][1]*V[0][1]+coeff(V)*W[0][1]*W[0][1])+de[0]*de[1]*de[2]
    box = hull(l,h)
    _,X = c.charged(q,box)
    B = mat(lambda i,j:D[i][j]-sum(dd)*U[i][j]/sum(du))
    d = -2*c.dot(X,B)/c.dot(W,W)
    slope = (B[2][2]*(X[0][1]*X[0][1]+coeff(X)*W[0][1]*W[0][1])+
             X[2][2]*(2*X[0][1]*B[0][1]+d*W[0][1]*W[0][1]))
    check(slope.sig()!=0)
    b = bisect(f,l,h)
    ce = sign*coeff(c.charged(q,b)[1]).sqrt()
    return b,ce,slope


def evaluate(p,q,b,ce,quark_angles,ml):
    E,M,r1,r2 = lepton_matrices(q,b,ce,p[5],ml,p[7])
    V = columns(E,q[5])
    H = mul(M,adj(M))
    C = mul(mul(adj(V),H),V)
    def det(x):
        a,d,f = [C[i][i].x-x for i in ix]
        u,v,w = C[0][1],C[0][2],C[1][2]
        return a*d*f+2*(u*w*v.bar()).x-a*w.sq()-d*v.sq()-f*u.sq()
    # Three changes of sign in disjoint positive intervals exhaust the cubic.
    lam = [bisect(det,*w) for w in [('0','.00005'),('.00005','.00015'),('.0015','.0035')]]
    def P(i):
        j,k = [m for m in ix if m!=i]
        def shift(a):
            return mat(lambda u,v:C[u][v]+(-lam[a] if u==v else 0))
        W = mul(shift(j),shift(k))
        z = 1/((lam[i]-lam[j])*(lam[i]-lam[k]))
        return mat(lambda u,v:W[u][v]*z)
    A,B,T = map(P,ix)
    J = (A[0][1]*B[1][0]).y
    ang,X,Y = mix(T[0][0].x,B[0][0].x,T[1][1].x,A[1][1].x,J)
    obs = quark_angles+ang+[lam[1]-lam[0],lam[2]-lam[0]]
    mee = mul(mul(adj(V),M),tr(adj(V)))[0][0].sq().sqrt()
    return dict(X=X,Y=Y,J=J,m1=1000*lam[0].sqrt(),mbb=1000*mee,obs=obs)


def absmax(x):
    return max(abs(x.l),abs(x.h))


def scores(ev,scale):
    # The first seven entries are fixed. Scale is relative to the given vector.
    obs = ev['obs']
    return c.scores(obs[:7]+[d*scale*scale for d in obs[7:]])


def domain(p,q,ce,scale):
    # After the simultaneous sign flip t -> -t, xi_d=zeta_e=+1.
    # sin(phi_d) != 0 selects a representative in (0,pi).
    u,d,al,be,t,cn,ml,mr = p
    au,ad = u*r('.428'),d*r('.0057')
    check(0<u.l<=u.h<S and 0<d.l<=d.h<S)
    check(0<absmax(al)<c.PI.l and 0<absmax(be)<c.PI.l)
    U,D,W,_,_,_ = q
    v = W[0][1]
    check(v.sig() != 0 and absmax(ce)<100*S)
    check(r('.01').l<cn.l<=cn.h<15*S)
    L,R = scale*ml,scale*mr
    check(r('.1').l<L.l<=L.h<100*S and r('.1').l<R.l<=R.h<100*S)
    # Sufficient for the lower bound on phi_d by sin(x) <= x for x>=0.
    sin2 = v*v/(D[0][1]*D[0][1]+v*v)
    code = (sin2.l>r('4e-8').h and au.l>r('.08').h and ad.l>r('.0008').h and
            12*S<L.l<=L.h<35*S and r('.4').h<R.l<=R.h<r('1.7').l)
    return dict(code_interior=code,mL=L.ver(),mR=R.ver())


def record(p,q,b,ce,ev,scale):
    sided,narrow,code = scores(ev,scale)
    return dict(**domain(p,q,ce,scale),b=b.ver(),ce=ce.ver(),sided=sided.ver(),
                narrow=narrow.ver(),code=code.ver(),m1=(ev['m1']*scale).ver(),
                mbb=(ev['mbb']*scale).ver(),J=ev['J'].ver(),X=ev['X'].ver())


def anchor(row):
    a = row['testigo']
    eu,ed,xi,ee,ze = a['sign']
    check(eu in [-1,1] and ed in [-1,1] and (xi,ee,ze)==(-1,-1,-1))
    check(a['ce'] in [-1,1] and row['aceptado'] and row['ce_menor_100'])
    p = [r(a[k]) for k in ('ru','rd','alpha','beta','t','cn','ml','mr')]
    p[4] = -p[4]
    q = quarks(p,eu,ed)
    b,ce,slope = solve(q,r(a['b0']),a['ce'])
    angles = c.ckm(q,p[4])
    def at(m):
        return evaluate(p,q,b,ce,angles,m)
    ev = at(p[6])
    ref = record(p,q,b,ce,ev,r(1))
    for k,j in [('code','chi'),('sided','chi_articulo'),('mbb','mbb_meV'),('m1','m1_meV')]:
        check(absmax(hull(*ref[k])-r(row[j])) < r('1e-7').l)
    check(ref['code_interior']==row['dentro_del_programa'])
    result = dict(id=row['id'],kind=row['tipo'],target=row['blanco'],raw=ref)
    target = r(row['blanco'])
    if row['tipo']=='mbb':
        scale = target/ev['mbb']
        check(scale.l>0)
        exact = record(p,q,b,ce,ev,scale)
        check((hull(*exact['mbb'])-target).sig()==0)
        result.update(exact=exact,scale=scale.ver())
    else:
        check(row['tipo']=='fase')
        z = phase(target*c.PI/180)
        def zero(m):
            e = at(m)
            return e['Y']*z.x-e['X']*z.y
        # Find a sign change first. No root between nominal and exact is assumed.
        m0 = p[6]
        s0 = zero(m0).sig()
        check(s0 != 0)
        others = (m0+sg*r(h) for h in ('1e-7','1e-6','1e-5','1e-4','.001','.01','.1') for sg in (-1,1))
        m1 = next(v for v in others if zero(v).sig()*s0==-1)
        low,high = sorted([m0,m1],key=lambda x:x.l)
        box = bisect(zero,low,high,45)
        lo,hi = I(box.l,box.l),I(box.h,box.h)
        left,right = zero(lo),zero(hi)
        check(left.sig()*right.sig()==-1)
        e = at(box)
        # Positive projection of the phase difference excludes the antipodal solution.
        normal = e['X']*z.x+e['Y']*z.y
        check(normal.sig()==1 and (e['Y']*z.x-e['X']*z.y).sig()==0)
        exact = record(p[:6]+[box,p[7]],q,b,ce,e,r(1))
        result.update(exact=exact,left=left.ver(),right=right.ver(),normal=normal.ver())
    return result


def main():
    start = time.monotonic()
    check(len(sys.argv)==3 and sys.argv[2] in ('pilot','rest','all'))
    raw = Path(sys.argv[1]).read_bytes()
    check(hashlib.sha256(raw).hexdigest()==DATA)
    rows = [json.loads(l,parse_float=str) for l in raw.splitlines()]
    indexed = {a['id']:a for a in rows}
    check(len(indexed)==len(rows))
    pilot = ('1-90-8','1-139-9','1-173-6','2-54-0')
    out = dict(data=DATA,base=BASE,mode=sys.argv[2],results=[],errors={})
    for k in IDS:
        if (sys.argv[2]=='pilot' and k not in pilot) or (sys.argv[2]=='rest' and k in pilot):
            continue
        try:
            out['results'].append(anchor(indexed[k]))
        except (ArithmeticError,ValueError,RuntimeError,AssertionError,StopIteration):
            import traceback
            out['errors'][k]=traceback.format_exc()
        print(k,round(time.monotonic()-start,2),file=sys.stderr,flush=True)
    out.update(seconds=time.monotonic()-start,control=not out['errors'])
    print(json.dumps(out,indent=1))


if __name__=='__main__':
    signal.alarm(165)
    main()
