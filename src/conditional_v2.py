"""Solve for the eight printed central values selected by the rank proof.
Two fixed starts, no search over which observable to leave out. Independent
verification by a contraction on a rational box. Python standard library only.
"""
import hashlib
import json
import math
from fractions import Fraction
from pathlib import Path
import signal
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
BASE = 'bbbec2031ed1260cc75fd62c896b4a9de4425538022a9e0bcf9574de46b26eb0'
RANK = 'd509cfc0a5879efebabcf6eb0bf7bb039601309f68f6bbf28e35e525bbbd28ab'
DATA = '88c387b832b74fd1ff74c8bc16431821b302500226efe8d8ec71499ed975b111'
for file,sha in [('certificate.py',BASE),('rank_check.py',RANK)]:
    if hashlib.sha256((HERE/file).read_bytes()).hexdigest()!=sha:
        raise RuntimeError(file)
import rank_check as g
import certificate as c
from certificate import I, S, Z, check, r, mat, mul, adj, ix
for module in (g,c):
    check(Path(module.__file__).resolve()==HERE/(module.__name__+'.py'))

N = range(10)
P,Q = r('.02249'),r('.3036')
DM = [r(0),r('7.388e-5'),r('2.509e-3')]
CENTER = [x-sum(DM)/3 for x in DM]
NAMES = 'ru rd alpha beta b ce t cn ml mr'.split()
STARTS = ('1-28-14','1-14-4')


def mag(x):
    return max(abs(x.l),abs(x.h))


def mid(x):
    a = (x.l+x.h)//2
    return I(a,a)


def tight_pi():
    # Machin's identity. For each positive arctangent, the first omitted
    # term after 70 terms is positive and bounds the remainder from above.
    def atan_inv(n):
        low = sum(Fraction((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(70))
        high = low+Fraction(1,141*n**141)
        return I(int(low*S),int(high*S)+1)
    p = 16*atan_inv(5)-4*atan_inv(239)
    check(c.PI.l<=p.l<p.h<=c.PI.h and p.h-p.l<100)
    return p


def targets():
    # Project |CKM|^2 to four independent traces, with eta_u=eta_d=+1.
    # c12,s12,c13,s13,c23,s23 are called a,b,d,e,f,h below.
    pi = tight_pi()
    z12,z13,z23,zd = [c.phase(x*pi/180) for x in c.values('13.028 .2408 2.783 69.16')]
    a,b,d,e,f,h = z12.x,z12.y,z13.x,z13.y,z23.x,z23.y
    row0 = [a*a*d*d, b*b*d*d, e*e]
    cd = b*b*f*f + a*a*h*h*e*e + 2*a*b*f*h*e*zd.x
    cb = h*h*d*d
    row1 = [cd,1-cd-cb,cb]
    prob = [row0,row1,[1-x-y for x,y in zip(row0,row1)]]
    check(all(w.l>0 for row in prob for w in row))
    u = c.values('-2.54e-6 .00137 .428')
    v = c.values('-6.56e-6 .000124 .0057')
    u,v = [x/u[2] for x in u],[x/v[2] for x in v]
    quark = [sum(a[i]*b[j]*prob[i][j] for i in ix for j in ix)
             for a in (u,[x*x for x in u]) for b in (v,[x*x for x in v])]
    w = [(1-P)*(1-Q),(1-P)*Q,P]
    t = [400*x for x in CENTER]
    return quark+[r(0),r(0),sum(x*x for x in t),sum(x*x*x for x in t),
                  sum(x*y for x,y in zip(t,w)),sum(x*x*y for x,y in zip(t,w))]


def equations(box,offset):
    # Two passes through the six-direction interval differentiation code.
    x = [g.axis(u,i-offset) if offset<=i<offset+6 else g.Dual(u) for i,u in enumerate(box)]
    b,ce,t,cn,ml,mr = x[4:]
    q = c.quarks(x[:4]+[t],1,g.Dual,g.phase)
    U,D,W,du,dd,ell = q
    A = mat(lambda i,j:Z(U[i][j],t*W[i][j])*(1/du[2]))
    B = mat(lambda i,j:Z(D[i][j],W[i][j])*(1/dd[2]))
    left = [g.trace(mul(L,R)) for L in (A,mul(A,A)) for R in (B,mul(B,B))]
    E,M,_,_ = c.lepton_matrices(q,b,ce,cn,ml,mr)
    el,mu,tau = ell
    gc = (g.trace(mul(E,E))-sum(z*z for z in ell))*10000
    gd = (-E[2][2].x*E[0][1].sq()-el*mu*tau)*10**11
    Pe = mul(g.shift(E,mu),g.shift(E,tau))
    Pe = mat(lambda i,j:Pe[i][j]*(1/((el-mu)*(el-tau))))
    H = mul(M,adj(M))
    T = g.shift(H,g.trace(H)/3)
    T = mat(lambda i,j:T[i][j]*400)
    T2 = mul(T,T)
    return left+[gc,gd,g.trace(T2),g.trace(mul(T2,T)),g.trace(mul(Pe,T)),g.trace(mul(Pe,T2))]


def value_and_jacobian(x):
    a,b = equations(x,0),equations(x,4)
    check(all((p.x-q.x).sig()==0 and (p.d[4]-q.d[0]).sig()==0 and
              (p.d[5]-q.d[1]).sig()==0 for p,q in zip(a,b)))
    return [p.x for p in a],[list(p.d[:4]+q.d) for p,q in zip(a,b)]


def inverse(jac):
    # Invert the midpoint exactly by elimination and round to any nearby
    # grid matrix R. The subsequent contraction test validates R itself.
    a = [[Fraction(mid(z).l,S) for z in row]+[Fraction(i==j) for j in N]
         for i,row in enumerate(jac)]
    for j in N:
        k = max(range(j,10),key=lambda i:abs(a[i][j]))
        a[k],a[j] = a[j],a[k]
        v = a[j][j]
        a[j] = [z/v for z in a[j]]
        for i in N:
            if i!=j:
                w = a[i][j]
                a[i] = [y-w*z for y,z in zip(a[i],a[j])]
    return [[I(int(y*S),int(y*S)) for y in row[10:]] for row in a]


def apply(A,y):
    return [sum(a*b for a,b in zip(row,y)) for row in A]


def subtract(x,y):
    return [a-b for a,b in zip(x,y)]


def newton(x,goal,steps):
    for k in range(steps):
        val,jac = value_and_jacobian(x)
        dx = apply(inverse(jac),subtract(val,goal))
        check(max(map(mag,dx))<500*S)
        x = [mid(z) for z in subtract(x,dx)]
        if max(map(mag,dx))<r('1e-49').l:
            return x
    raise ArithmeticError('Newton iteration did not settle')


def certify(center,goal):
    # x -> x-R f(x) is a contraction of the closed box into its interior.
    rad = r('1e-30').l
    box = [I(x.l-rad,x.h+rad) for x in center]
    val,J0 = value_and_jacobian(center)
    R = inverse(J0)
    err = max(map(mag,apply(R,subtract(val,goal))))
    vals,J = value_and_jacobian(box)
    check(all(t.sig()==0 for t in subtract(vals,goal)))
    lip = max(sum(mag(r(int(i==j))-sum(R[i][k]*J[k][j] for k in N)) for j in N) for i in N)
    check(lip<S and err*S+lip*rad<rad*S)
    return box,dict(radius=c.decimal(rad),center_correction_max=c.decimal(err),
                    contraction_upper=c.decimal(lip))


def observables(box):
    ru,rd,alpha,beta,b,ce,t,cn,ml,mr = box
    check(0<ru.l<=ru.h<S and 0<rd.l<=rd.h<S)
    check(all(v.sig()!=0 and mag(v)<c.PI.l for v in (alpha,beta)))
    check(r('.01').l<cn.l<=cn.h<15*S and all(r('.1').l<a.l<=a.h<100*S for a in (ml,mr)))
    q = c.quarks(box[:4]+[t],1)
    U,D,W,du,dd,ell = q
    v = W[0][1]
    check(v.sig()!=0)
    sin2 = v*v/(D[0][1]*D[0][1]+v*v)
    code_box = (sin2.l>r('4e-8').h and (ru*r('.428')).l>r('.08').h and
                (rd*r('.0057')).l>r('.0008').h and 12*S<ml.l<=ml.h<35*S and
                r('.4').h<mr.l<=mr.h<r('1.7').l and mag(ce)<100*S)
    # c.ckm checks positive quark J and the first quadrant. The four traces
    # and fixed spectra determine all CKM probabilities by Vandermonde inversion.
    angles = c.ckm(q,t)
    check(all((x-y).sig()==0 for x,y in zip(angles,c.values('13.028 2.783 .2408 69.16'))))
    E,M,r1,r2 = c.lepton_matrices(q,b,ce,cn,ml,mr)
    V = c.columns(E,ell)
    H = mul(mul(adj(V),mul(M,adj(M))),V)
    mean = sum(H[i][i].x for i in ix)/3
    lam = [mean+x for x in CENTER]
    check(lam[0].l>0 and lam[0].h<lam[1].l and lam[1].h<lam[2].l)
    # At the fixed point the trace-free invariants force precisely CENTER.
    def projector(i):
        j,k = [m for m in ix if m!=i]
        def shift(e):
            return mat(lambda u,v:H[u][v]+(-lam[e] if u==v else 0))
        w = mul(shift(j),shift(k))
        z = 1/((lam[i]-lam[j])*(lam[i]-lam[k]))
        return mat(lambda u,v:w[u][v]*z)
    A,B,T = map(projector,ix)
    J = (A[0][1]*B[1][0]).y
    ang,X,Y = c.mix(T[0][0].x,B[0][0].x,T[1][1].x,A[1][1].x,J)
    check((ang[0]-Q).sig()==0 and (ang[2]-P).sig()==0)
    # Floating point only proposes a phase bracket. Both tests are interval tests.
    guess = math.degrees(math.atan2(mid(Y).l,mid(X).l))%360
    n = round(guess*10**5)
    lo,hi = r(n-1)/100000,r(n+1)/100000
    def phase_side(a):
        u = c.phase(a*c.PI/180)
        check((X*u.x+Y*u.y).l>0)
        return (Y*u.x-X*u.y).sig()
    check(0<lo.l<hi.h<360*S and phase_side(lo)==1 and phase_side(hi)==-1)
    mee = mul(mul(adj(V),M),c.tr(adj(V)))[0][0].sq().sqrt()
    dev = ang[1]-r('.470')
    check(dev.sig()!=0)
    pull = dev/r('.017' if dev.sig()>0 else '.014')
    values = dict(s23=ang[1],chi_sided=pull*pull,pull=pull,m1_meV=1000*lam[0].sqrt(),
                  mbb_meV=1000*mee,delta_deg=c.hull(lo,hi),J=J,r1=r1,r2=r2,r3=t*r1)
    return dict(code_interior=code_box,**{k:v.ver() for k,v in values.items()})


def run(row,goal):
    a = row['testigo']
    check(a['sign']==[1,1,-1,-1,-1] and row['aceptado'] and row['ce_menor_100'])
    x = [r(a[k]) for k in ('ru','rd','alpha','beta','b0')]+[r(row['ce']),-r(a['t'])]+[
        r(a[k]) for k in ('cn','ml','mr')]
    init,_ = value_and_jacobian(x)
    for count in (1,8):
        y = x
        try:
            for k in range(1,count+1):
                gk = goal if k==count else [mid(v+(w-v)*k/count) for v,w in zip(init,goal)]
                y = newton(y,gk,12)
            cert,stats = certify(y,goal)
            return dict(id=row['id'],steps=count,proof=stats,box={k:v.ver() for k,v in zip(NAMES,cert)},
                        prediction=observables(cert))
        except ArithmeticError:
            if count==8:
                raise


def main():
    start = time.monotonic()
    check(len(sys.argv)==2)
    raw = Path(sys.argv[1]).read_bytes()
    check(hashlib.sha256(raw).hexdigest()==DATA)
    rows = [json.loads(l,parse_float=str) for l in raw.splitlines()]
    targets_8 = targets()
    out = dict(data=DATA,base=BASE,rank=RANK,results=[],errors={})
    for key in STARTS:
        try:
            row, = [v for v in rows if v['id']==key]
            out['results'].append(run(row,targets_8))
        except (ArithmeticError,RuntimeError,ValueError):
            out['errors'][key] = traceback.format_exc()
        print(key,round(time.monotonic()-start,2),file=sys.stderr,flush=True)
    out.update(seconds=time.monotonic()-start,control=not out['errors'])
    print(json.dumps(out,indent=1))


if __name__=='__main__':
    signal.alarm(165)
    main()
