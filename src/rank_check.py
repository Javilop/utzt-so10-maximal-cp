"""An 8-dimensional local-rank certificate for the nine-observable map.
Use after certificate.py. All derivatives are first-order dual numbers with
outward interval coefficients. Only the standard library is needed.
"""
from pathlib import Path
from hashlib import sha256
import itertools
import json
import signal
import time

src = Path(__file__).with_name('certificate.py')
if sha256(src.read_bytes()).hexdigest()!='bbbec2031ed1260cc75fd62c896b4a9de4425538022a9e0bcf9574de46b26eb0':
    raise ValueError('certificate.py')
import certificate as c
if Path(c.__file__).resolve()!=src.resolve():
    raise ValueError('unexpected module')
from certificate import r,Z,ix,mat,mul,adj,check

axes = range(6)
zero = tuple(r(0) for _ in axes)


class Dual:
    def __init__(self,x,d=zero):
        self.x = r(x)
        self.d = d
    def __add__(self,a):
        a = cast(a)
        return Dual(self.x+a.x,tuple(x+y for x,y in zip(self.d,a.d)))
    __radd__ = __add__
    def __neg__(self):
        return Dual(-self.x,tuple(-x for x in self.d))
    def __sub__(self,a):
        return self+(-cast(a))
    def __rsub__(self,a):
        return -self+a
    def __mul__(self,a):
        a = cast(a)
        return Dual(self.x*a.x,tuple(x*a.x+self.x*y for x,y in zip(self.d,a.d)))
    __rmul__ = __mul__
    def inv(self):
        z = 1/self.x
        return Dual(z,tuple(-z*z*x for x in self.d))
    def __truediv__(self,a):
        return self*cast(a).inv()
    def __rtruediv__(self,a):
        return self.inv()*a
    def sqrt(self):
        z = self.x.sqrt()
        return Dual(z,tuple(x/(2*z) for x in self.d))


def cast(x):
    return x if isinstance(x,Dual) else Dual(x)


def axis(x,i):
    return Dual(x,tuple(r(int(j==i)) for j in axes))


def phase(a):
    w = c.phase(a.x)
    return Z(Dual(w.x,tuple(-w.y*x for x in a.d)),
             Dual(w.y,tuple(w.x*x for x in a.d)))


def trace(A):
    z = sum(A[i][i] for i in ix)
    check(z.y.x.sig()==0 and all(t.sig()==0 for t in z.y.d))
    return z.x


def shift(A,x):
    return mat(lambda i,j:A[i][j]+(-x if i==j else 0))


def determinant(M):
    n = len(M)
    total = r(0)
    for p in itertools.permutations(range(n)):
        z = r(1)
        for i,j in enumerate(p):
            z = z*M[i][j]
            if sum(k>j for k in p[:i])%2:
                z = -z
        total = total+z
    return total


def quark_block(p,eta):
    # Rows (i,j)=(1,1),(1,2),(2,1),(2,2), columns ru,rd,alpha,beta.
    # The fifth column, for t, vanishes identically.
    a = [axis(p[i],i) for i in range(5)]
    U,D,W,du,dd,_ = c.quarks(a,eta,Dual,phase)
    A = mat(lambda i,j:Z(U[i][j],a[4]*W[i][j])*(1/du[2]))
    B = mat(lambda i,j:Z(D[i][j],W[i][j])*(1/dd[2]))
    q = [trace(mul(L,R)) for L in (A,mul(A,A)) for R in (B,mul(B,B))]
    check(all(y.d[4].sig()==0 for y in q))
    return [list(y.d[:4]) for y in q]


def lepton_block(p,eta,b,ce,ml):
    # Variables in order b, ce, t, cnu, mL, mR. Other inputs are constant.
    b,ce,t,cn,mL,mR = [axis(x,i) for i,x in enumerate([b,ce,p[4],p[5],ml,p[7]])]
    a = [Dual(x) for x in p[:4]]+[t]
    q = c.quarks(a,eta,Dual,phase)
    E,M,_,_ = c.lepton_matrices(q,b,ce,cn,mL,mR)
    e,mu,tau = q[5]
    gc = (trace(mul(E,E))-sum(x*x for x in q[5]))*10000
    gd = (-E[2][2].x*E[0][1].sq()-e*mu*tau)*10**11
    check(gc.x.sig()==0 and gd.x.sig()==0)
    # P_e is a projector on the constraint surface. This formula extends
    # it off that surface, where only its tangential derivative is used.
    Pe = mul(shift(E,mu),shift(E,tau))
    Pe = mat(lambda i,j:Pe[i][j]*(1/((e-mu)*(e-tau))))
    H = mul(M,adj(M))
    T = shift(H,trace(H)/3)
    T = mat(lambda i,j:T[i][j]*400)
    T2 = mul(T,T)
    rows = [gc,gd,trace(T2),trace(mul(T2,T)),trace(mul(Pe,T)),trace(mul(Pe,T2))]
    return [list(y.d) for y in rows]


def record(M):
    z = determinant(M)
    check(z.sig()!=0)
    return dict(det=z.ver(),matrix=[[x.ver() for x in row] for row in M])


def prove(label):
    p = c.values(c.POINTS[label])
    eta,_,_,_,l,h = c.WINDOW[label]
    q = c.quarks(p,eta)
    b,ce,_ = c.solve(q,label)
    result = dict(quark=record(quark_block(p,eta)))
    for key,ml in [('initial',p[6]),('crossing',c.hull(l,h))]:
        M = lepton_block(p,eta,b,ce,ml)
        G = [row[:2] for row in M[:2]]
        result[key] = dict(constraints=record(G),augmented=record(M),
                           reduced_det=(determinant(M)/determinant(G)).ver())
    return result


if __name__=='__main__':
    signal.alarm(60)
    start = time.monotonic()
    out = dict(control=False)
    try:
        for label in ('A','B'):
            out[label] = prove(label)
        out['control'] = True
    except Exception:
        import traceback
        out['error'] = traceback.format_exc()
    out['seconds'] = time.monotonic()-start
    print(json.dumps(out,indent=2))
