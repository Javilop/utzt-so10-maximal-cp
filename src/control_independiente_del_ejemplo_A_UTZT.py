"""Comprobación independiente de A de la nota que entregó Javi, ajena al 45+126+10.
Solo biblioteca estándar. Sin lectura de código ajeno ni de datos externos.
Intervalos enteros de paso 10^-90. Los float se usan solo al informar.
Prueba dos cosas distintas: existencia de δ=90° y efecto de variar t a siete
parámetros fijos. No optimiza, no evalúa una verosimilitud experimental.
"""
import json,signal,time
from fractions import Fraction
from math import isqrt
start = time.monotonic()
signal.alarm(40)
S = 10**90
ix = range(3)


def exige(cond):
    if not cond:
        raise ArithmeticError('condición no certificada')


class I:
    def __init__(self,l,h):
        exige(l<=h)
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
        exige(a.l*a.h>0)
        return self*I(S*S//a.h,-((-S*S)//a.l))
    def __rtruediv__(self,a):
        return r(a)/self
    def sqrt(self):
        exige(self.l>0)
        return I(isqrt(self.l*S),isqrt(self.h*S)+1)
    def sig(self):
        return 1 if self.l>0 else -1 if self.h<0 else 0
    def ver(self):
        return [self.l/S,self.h/S]


def r(x):
    if isinstance(x,I): return x
    a = Fraction(x)*S
    exige(a.denominator==1)
    return I(a.numerator,a.numerator)


def hull(x,y):
    return I(r(x).l,r(y).h)


def raiz(f,l,h):
    l,h = r(l),r(h)
    s = f(l).sig()
    exige(l.h<h.l and s*f(h).sig()==-1)
    for _ in range(170):
        m = (l+h)/2
        a = f(m).sig()
        if not a: break
        if a==s: l=m
        else: h=m
    return hull(l,h)


class Z:
    def __init__(self,x,y=0):
        self.x,self.y = r(x),r(y)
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


def fase(x):
    # Taylor de exp(ix) de grado 80. Para |x| <= 2 el resto <= 2^81/81! < 1e-80.
    exige(-2*S<=x.l<=x.h<=2*S)
    z = Z(1)
    for j in range(80,0,-1):
        z = Z(0,x/j)*z+1
    e = I(-10**10,10**10)
    return z+Z(e,e)


def mat(f):
    return [[f(i,j) for j in ix] for i in ix]


def mul(A,B):
    return mat(lambda i,j:sum(A[i][k]*B[k][j] for k in ix))


def tr(A):
    return mat(lambda i,j:A[j][i])


def adj(A):
    return mat(lambda i,j:A[j][i].bar())


def matriz(y,a):
    u,v,w = y
    ex = (-u,v,w)
    A = w*a
    return [[r(0),(u*v*w/A).sqrt(),r(0)],
            [(u*v*w/A).sqrt(),sum(ex)-A,((A+u)*(A-v)*(w-A)/A).sqrt()],
            [r(0),((A+u)*(A-v)*(w-A)/A).sqrt(),A]],ex


def columnas(Y,lam):
    # Ecuaciones de las filas 1 y 3. La segunda se sigue del determinante.
    V = []
    for l in lam:
        a = [Y[0][1]*(1/l),Z(1),Y[2][1]*(1/(l-Y[2][2].x))]
        q = 1/sum(z.sq() for z in a).sqrt()
        V.append([z*q for z in a])
    return tr(V)


def mezcla(a,u,v,h,J):
    b,c = u/(1-a),v/(1-a)
    for z in [a,b,c]:
        exige(0<z.l<=z.h<S)
    return [b,c,a],h-b*(1-c)-(1-b)*c*a,2*J/(1-a)


def ckm(V):
    J = (V[0][0]*V[1][0].bar()*V[1][1]*V[0][1].bar()).y
    ang,X,Y = mezcla(V[0][2].sq(),V[0][1].sq(),V[1][2].sq(),V[1][0].sq(),J)
    pi = hull('3.14159265358979323846264338327950288','3.14159265358979323846264338327950289')
    q = [hull(l,h) for l,h in [('13.025117978','13.025117979'),('2.781563030','2.781563031'),
                                ('.2421924111','.2421924112'),('67.07475572','67.07475573')]]
    exige(X.l>0 and Y.l>0)
    for i,w in enumerate(q):
        for j,t in [(-1,w.l),(1,w.h)]:
            p = fase(pi*I(t,t)/180)
            z = p.y*p.y-ang[i] if i<3 else p.y*X-p.x*Y
            exige(z.sig()==j)
    return q


def entrada(t,verificar=True):
    # testigos.json A, signos +,+,+,-,+, ce negativo. Cambiar solo t=r3/r1.
    U,du = matriz(list(map(r,['.00000254','.00137','.428'])),r('.8428968086167279'))
    D,dd = matriz(list(map(r,['.00000656','.000124','.0057'])),r('.830025548957919'))
    de = list(map(r,['.00000270341','-.000570705','.0097020']))
    W = mat(lambda i,j:r(0))
    alpha,beta = r('1.5430270561197417'),r('1.4253981935021094')
    for i,angle in enumerate([alpha,beta-alpha]):
        j = i+1
        e = fase(angle)
        z = e*(-t*D[i][j])+U[i][j]
        z = z*(1/z.sq().sqrt())
        v = z*e.bar()*D[i][j]
        W[i][j],W[j][i] = v.y,-v.y
        D[i][j] = D[j][i] = v.x
        U[i][j] = U[j][i] = z.x*U[i][j]
    tu,td,te = sum(du),sum(dd),sum(de)
    def dot(X,Y):
        return sum(X[i][j]*Y[i][j] for i in ix for j in ix)
    def V(b):
        return mat(lambda i,j:(te-b*td)*U[i][j]/tu+b*D[i][j])
    def coeff(b):
        A = V(b)
        return (sum(x*x for x in de)-dot(A,A))/dot(W,W)
    def det(b):
        A = V(b)
        return A[2][2]*(A[0][1]*A[0][1]+coeff(b)*W[0][1]*W[0][1])+de[0]*de[1]*de[2]
    box = hull('-1.388050','-1.388040')
    # Control del signo de la derivada a lo largo de la misma rama.
    X = V(box)
    B = mat(lambda i,j:D[i][j]-td*U[i][j]/tu)
    d = -2*dot(X,B)/dot(W,W)
    slope = (B[2][2]*(X[0][1]*X[0][1]+coeff(box)*W[0][1]*W[0][1])+
             X[2][2]*(2*X[0][1]*B[0][1]+d*W[0][1]*W[0][1]))
    exige(slope.sig()!=0)
    b = raiz(det,'-1.388050','-1.388040')
    ce = -coeff(b).sqrt()
    r1 = -(te-b*td)/tu/(b-1)
    r2 = 1+4/(b-1)
    F = mat(lambda i,j:(U[i][j]-D[i][j]/r1)/(r2-1))
    E = mat(lambda i,j:Z(V(b)[i][j],ce*W[i][j]))
    N = mat(lambda i,j:Z(U[i][j]-4*r2*F[i][j],r('.08441187545118534')*W[i][j]/r1))
    c,d,e,f = F[0][1],F[1][1],F[1][2],F[2][2]
    Fi = [[(e*e/f-d)/(c*c),1/c,-e/(c*f)],[1/c,0,0],[-e/(c*f),0,1/f]]
    L = mul(mul(N,Fi),tr(N))
    q = None
    if verificar:
        Vu = columnas(mat(lambda i,j:Z(U[i][j],t*W[i][j])),du)
        Vd = columnas(mat(lambda i,j:Z(D[i][j],W[i][j])),dd)
        q = ckm(mul(adj(Vu),Vd))
    return q,columnas(E,de),F,L,b,ce


def neutrinos(env,mL):
    q,E,F,L,b,ce = env
    M = mat(lambda i,j:L[i][j]*r('-.5711755515191169')+mL*F[i][j])
    H = mul(M,adj(M))
    C = mul(mul(adj(E),H),E)
    def det(x):
        a,d,f = [C[i][i].x-x for i in ix]
        b,c,e = C[0][1],C[0][2],C[1][2]
        return a*d*f+2*(b*e*c.bar()).x-a*e.sq()-d*c.sq()-f*b.sq()
    # Tres cambios de signo en intervalos disjuntos agotan la cúbica hermítica.
    lam = [raiz(det,*w) for w in [('.000010','.000013'),('.00008','.00009'),('.0024','.0026')]]
    def P(i):
        j,k = [m for m in ix if m!=i]
        def shift(a):
            return mat(lambda u,v:C[u][v]+(-lam[a] if u==v else 0))
        W = mul(shift(j),shift(k))
        z = 1/((lam[i]-lam[j])*(lam[i]-lam[k]))
        return mat(lambda u,v:W[u][v]*z)
    A,B,T = map(P,ix)
    J = (A[0][1]*B[1][0]).y
    ang,X,Y = mezcla(T[0][0].x,B[0][0].x,T[1][1].x,A[1][1].x,J)
    exige(J.l>0)
    obs = q+ang+[lam[1]-lam[0],lam[2]-lam[0]]
    def datos(s): return list(map(r,s.split()))
    z = datos('13.028 2.783 .2408 69.16 .3036 .470 .02249 7.388e-5 2.509e-3')
    lo = datos('.034 .034 .0074 3.09 .0064 .014 .00057 7.8e-7 2.5e-5')
    hi = datos('.034 .034 .0074 3.09 .0064 .017 .00057 7.8e-7 2.7e-5')
    d = [x-y for x,y in zip(obs,z)]
    exige(all(x.sig() for x in d))
    def chi(s):
        return sum((x/u)*(x/u) for x,u in zip(d,s))
    c = chi([l if x.sig()<0 else h for x,l,h in zip(d,lo,hi)])
    peor = chi(lo)
    exige(peor.h<r('.76').l and c.h<r('.717').l)
    return dict(X=X,J=J,chi2=c,chi2_estrecho=peor,traza_eV2=sum(H[i][i].x for i in ix),
                s12=ang[0],s23=ang[1],s13=ang[2],d21=obs[-2],d31=obs[-1],b=b,ce=ce)


def informa(d):
    return {k:x.ver() for k,x in d.items()}


if __name__=='__main__':
    t = r('53.68819832354155')
    ml = r('14.327052805697651')
    env = entrada(t)
    a = neutrinos(env,ml)
    # Positividad de J y encierro simultáneo en TODA la caja, también en el cero.
    l = r('14.327052777456867342103144')
    h = r('14.327052777456867342103145')
    xl = neutrinos(env,l)['X']
    xh = neutrinos(env,h)['X']
    cruce = neutrinos(env,hull(l,h))
    exige(xl.sig()==-1 and xh.sig()==1 and cruce['X'].sig()==0)
    # Segunda prueba. Misma rama de b en todo el segmento en t, espectros
    # cargados y los siete parámetros fijos. Comparamos dos extremos exactos.
    t1 = t+r('1e-8')
    entrada(hull(t,t1),False)
    a1 = neutrinos(entrada(t1),ml)
    dif = {k:a1[k]-a[k] for k in ('traza_eV2','X','d21','d31')}
    exige(all(x.sig() for x in dif.values()))
    print(json.dumps(dict(A=informa(a),ckm=[x.ver() for x in env[0]],X_izq=xl.ver(),
        X_der=xh.ver(),cruce=informa(cruce),t_mas_1e_8=informa(a1),diferencia=informa(dif),
        segundos=time.monotonic()-start,control=True),ensure_ascii=False))
