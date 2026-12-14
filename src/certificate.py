"""Interval certificates for the two phase crossings. Python 3, stdlib only.

All intervals have integer endpoints scaled by 10**90. Signs are tested
before output formatting. Output decimal endpoints are rounded outwards.
This file does not read another program or any data file.
"""
from fractions import Fraction
from math import isqrt
import json
import signal
import time

S = 10**90
ix = range(3)


def check(ok):
    if not ok:
        raise ArithmeticError('uncertified condition')


def decimal(x):
    a,b = divmod(abs(x),S)
    return ('-' if x<0 else '')+str(a)+'.'+str(b).rjust(90,'0')



class I:
    def __init__(self,l,h):
        check(l<=h)
        self.l,self.h = l,h
    def __add__(self,a):
        a = r(a)
        return I(self.l+a.l,self.h+a.h)
    __radd__ = __add__
    def __neg__(self):
        return I(-self.h,-self.l)
    def __sub__(self,a):
        return self+(-r(a))
    def __rsub__(self,a):
        return -self+a
    def __mul__(self,a):
        a = r(a)
        p = [x*y for x in (self.l,self.h) for y in (a.l,a.h)]
        return I(min(p)//S,-((-max(p))//S))
    __rmul__ = __mul__
    def __truediv__(self,a):
        a = r(a)
        check(a.l*a.h>0)
        return self*I(S*S//a.h,-((-S*S)//a.l))
    def __rtruediv__(self,a):
        return r(a)/self
    def sqrt(self):
        check(self.l>0)
        return I(isqrt(self.l*S),isqrt(self.h*S)+1)
    def sig(self):
        return 1 if self.l>0 else -1 if self.h<0 else 0
    def ver(self):
        return [decimal(self.l),decimal(self.h)]


def r(x):
    if isinstance(x,I): return x
    check(isinstance(x,(int,str)))
    a = Fraction(x)*S
    check(a.denominator==1)
    return I(a.numerator,a.numerator)


def hull(x,y):
    return I(r(x).l,r(y).h)


def bisect(f,l,h,steps=170):
    l,h = r(l),r(h)
    s = f(l).sig()
    check(l.h<h.l and s*f(h).sig()==-1)
    for _ in range(steps):
        m = (l+h)/2
        a = f(m).sig()
        if not a: break
        if a==s: l=m
        else: h=m
    return hull(l,h)


class Z:
    def __init__(self,x,y=0):
        self.x = r(x) if isinstance(x,(str,int)) else x
        self.y = r(y) if isinstance(y,(str,int)) else y
    def bar(self):
        return Z(self.x,-self.y)
    def sq(self):
        return self.x*self.x+self.y*self.y
    def __add__(self,b):
        if not isinstance(b,Z): b = Z(b)
        return Z(self.x+b.x,self.y+b.y)
    __radd__ = __add__
    def __mul__(self,b):
        if not isinstance(b,Z): b = Z(b)
        return Z(self.x*b.x-self.y*b.y,self.x*b.y+self.y*b.x)


def phase(x):
    # Taylor expansion of exp(ix) at x/4. The absolute remainder in
    # either component is bounded by 2**81 / 81! < 10**(-80).
    x = x/4
    check(-2*S<=x.l<=x.h<=2*S)
    z = Z(1)
    for j in range(80,0,-1):
        z = Z(0,x/j)*z+1
    e = I(-10**10,10**10)
    z = z+Z(e,e)
    z = z*z
    return z*z


def mat(f):
    return [[f(i,j) for j in ix] for i in ix]


def mul(A,B):
    return mat(lambda i,j:sum(A[i][k]*B[k][j] for k in ix))


def tr(A):
    return mat(lambda i,j:A[j][i])


def adj(A):
    return mat(lambda i,j:A[j][i].bar())


def values(s):
    return [r(x) for x in s.split()]


# Input order: Au/yt, Ad/yb, phi1, phi2, t, cnu, mL, mR.
POINTS = {
    'A': ('0.8428968086167279 0.830025548957919 1.5430270561197417 '
          '1.4253981935021094 53.68819832354155 0.08441187545118534 '
          '14.327052805697651 0.5711755515191169'),
    'B': ('0.8496740807409474 0.8489974812103809 4.688547818261664 '
          '4.55400029621583 137.01433147603055 0.10698093408617894 '
          '14.015339147160915 0.5258899175853214')
}
# eta_u, sign of ce, endpoints for b, endpoints for mL at the crossing.
WINDOW = {
    'A': (1,-1,'-1.388050','-1.388040','14.327052777456867342103144',
          '14.327052777456867342103145'),
    'B': (-1,1,'-1.394785','-1.394775','14.015339104954135937901949',
          '14.015339104954135937901950')
}
PI = hull('3.14159265358979323846264338327950288',
          '3.14159265358979323846264338327950289')


def template(y,a,eta):
    u,v,w = y
    eig = (-eta*u,eta*v,w)
    A = w*a
    C = (u*v*w/A).sqrt()
    B = ((A+eta*u)*(A-eta*v)*(w-A)/A).sqrt()
    return [[u*0,C,u*0],[C,sum(eig)-A,B],[u*0,B,A]],eig


def quarks(p,eta,cast=r,exp=phase):
    # The optional functions allow automatic differentiation in rank_check.py.
    u,d,alpha,beta,t = p[:5]
    U,du = template(list(map(cast,('0.00000254','0.00137','0.428'))),u,eta)
    D,dd = template(list(map(cast,('0.00000656','0.000124','0.0057'))),d,1)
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


def charged(q,b):
    U,D,W,du,dd,de = q
    a = (sum(de)-b*sum(dd))/sum(du)
    V = mat(lambda i,j:a*U[i][j]+b*D[i][j])
    return a,V


def dot(A,B):
    return sum(A[i][j]*B[i][j] for i in ix for j in ix)


def solve(q,label):
    U,D,W,du,dd,de = q
    _,sign,l,h,*_ = WINDOW[label]
    def coeff(V):
        return (sum(x*x for x in de)-dot(V,V))/dot(W,W)
    def f(b):
        a,V = charged(q,b)
        return V[2][2]*(V[0][1]*V[0][1]+coeff(V)*W[0][1]*W[0][1])+de[0]*de[1]*de[2]
    box = hull(l,h)
    _,X = charged(q,box)
    B = mat(lambda i,j:D[i][j]-sum(dd)*U[i][j]/sum(du))
    d = -2*dot(X,B)/dot(W,W)
    slope = (B[2][2]*(X[0][1]*X[0][1]+coeff(X)*W[0][1]*W[0][1])+
             X[2][2]*(2*X[0][1]*B[0][1]+d*W[0][1]*W[0][1]))
    check(slope.sig()!=0)
    b = bisect(f,l,h)
    ce = sign*coeff(charged(q,b)[1]).sqrt()
    return b,ce,slope


def lepton_matrices(q,b,ce,cn,ml,mr):
    U,D,W,du,dd,de = q
    a,V = charged(q,b)
    r1 = -a/(b-1)
    r2 = 1+4/(b-1)
    F = mat(lambda i,j:(U[i][j]-D[i][j]/r1)/(r2-1))
    E = mat(lambda i,j:Z(V[i][j],ce*W[i][j]))
    N = mat(lambda i,j:Z(U[i][j]-4*r2*F[i][j],cn*W[i][j]/r1))
    c,d,e,f = F[0][1],F[1][1],F[1][2],F[2][2]
    Fi = [[(e*e/f-d)/(c*c),1/c,-e/(c*f)],[1/c,0,0],[-e/(c*f),0,1/f]]
    L = mul(mul(N,Fi),tr(N))
    M = mat(lambda i,j:L[i][j]*(-mr)+ml*F[i][j])
    return E,M,r1,r2


def columns(Y,lam):
    # Rows 1 and 3 of (Y-lambda I)x=0, with x_2=1 before normalization.
    V = []
    for l in lam:
        a = [Y[0][1]*(1/l),Z(1),Y[2][1]*(1/(l-Y[2][2].x))]
        q = 1/sum(z.sq() for z in a).sqrt()
        V.append([z*q for z in a])
    return tr(V)


def mix(a,u,v,h,J):
    b,c = u/(1-a),v/(1-a)
    for z in (a,b,c):
        check(0<z.l<=z.h<S)
    return [b,c,a],h-b*(1-c)-(1-b)*c*a,2*J/(1-a)


def ckm(q,t):
    U,D,W,du,dd,de = q
    Vu = columns(mat(lambda i,j:Z(U[i][j],t*W[i][j])),du)
    Vd = columns(mat(lambda i,j:Z(D[i][j],W[i][j])),dd)
    V = mul(adj(Vu),Vd)
    J = (V[0][0]*V[1][0].bar()*V[1][1]*V[0][1].bar()).y
    ang,X,Y = mix(V[0][2].sq(),V[0][1].sq(),V[1][2].sq(),V[1][0].sq(),J)
    check(X.l>0 and Y.l>0)
    # First quadrant for all four quark angles in these examples.
    def diff_degrees(a,i):
        z = phase(PI*a/180)
        return z.y*z.y-ang[i] if i<3 else z.y*X-z.x*Y
    return [bisect(lambda a:diff_degrees(a,i),0,90,64) for i in range(4)]


def scores(obs):
    z = values('13.028 2.783 .2408 69.16 .3036 .470 .02249 7.388e-5 2.509e-3')
    lo = values('.034 .034 .0074 3.09 .0064 .014 .00057 7.8e-7 2.5e-5')
    hi = values('.034 .034 .0074 3.09 .0064 .017 .00057 7.8e-7 2.7e-5')
    d = [x-y for x,y in zip(obs,z)]
    check(len(obs)==9 and all(x.sig() for x in d))
    def chi(v,s):
        return sum((x/u)*(x/u) for x,u in zip(v,s))
    c = chi(d,[l if x.sig()<0 else h for x,l,h in zip(d,lo,hi)])
    code = [x*PI/180 for x in obs[:4]]+obs[4:]
    nominal = values('.22739 .04858 .004202 1.207 .3036 .47 .02249 7.3879e-5 .002509')
    sigma = values('.0006 .0006 .00013 .054 .0064 .016 .00057 7.83e-7 2.7e-5')
    return c,chi(d,lo),chi([x-y for x,y in zip(code,nominal)],sigma)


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
    lam = [bisect(det,*w) for w in [('.000008','.000013'),('.00008','.00009'),('.0024','.0026')]]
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
    c,n,k = scores(obs)
    mee = mul(mul(adj(V),M),tr(adj(V)))[0][0].sq().sqrt()
    return dict(X=X,J=J,chi2=c,narrow=n,code=k,m1_meV=1000*lam[0].sqrt(),
                mee_meV=1000*mee,mL=ml,s12=ang[0],s23=ang[1],s13=ang[2],
                d21=obs[-2],d31=obs[-1],b=b,ce=ce,r1=r1,r2=r2,r3=r1*p[4],
                gap12=lam[1]-lam[0],gap23=lam[2]-lam[1],x1=lam[0],x2=lam[1],x3=lam[2])


def certify(label):
    p = values(POINTS[label])
    eta,sign,_,_,l,h = WINDOW[label]
    q = quarks(p,eta)
    b,ce,slope = solve(q,label)
    Q = ckm(q,p[4])
    def at(m):
        return evaluate(p,q,b,ce,Q,m)
    l,h = r(l),r(h)
    left,right = at(l)['X'],at(h)['X']
    box = at(hull(l,h))
    nominal = at(p[6])
    check(l.h<h.l and left.sig()*right.sig()==-1 and box['X'].sig()==0)
    check(box['J'].sig()==(1 if label=='A' else -1))
    check(box['narrow'].h<r('.75863' if label=='A' else '4.21221').l)
    if label=='B':
        check(box['chi2'].l>4*S and box['code'].l>4*S)
    check(0<(p[6]-h).l and (p[6]-l).h<r('3e-8' if label=='A' else '5e-8').l)
    show = lambda a:{k:x.ver() for k,x in a.items()}
    return dict(ckm=[a.ver() for a in Q],slope=slope.ver(),initial=show(nominal),
                left_X=left.ver(),right_X=right.ver(),crossing=show(box))


if __name__=='__main__':
    signal.alarm(60)
    start = time.monotonic()
    out = dict(control=False)
    try:
        for label in ('A','B'):
            out[label] = certify(label)
        out['control'] = True
    except Exception:
        import traceback
        out['error'] = traceback.format_exc()
    out['seconds'] = time.monotonic()-start
    print(json.dumps(out,indent=2))
