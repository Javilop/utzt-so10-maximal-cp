"""Two extensions of one quark class. Shared ru,rd,alpha,beta.
Seventeen exact equations in seventeen unknowns, adapted from paired_decimal.
Seven exact decimal targets suggested by the numerical comparison. Solve
for the common quark phase and atmospheric probability. No global exclusion.
The stricter test below four failed. Test the original main cut and
also verify explicitly that the strict cut fails in all three conventions.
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
DATA = 'b6805deb4b1d4fb4931d28eb0e4cd4817921a10c7d84d911848e0a8c7094a302'
for file,sha in [('certificate.py',BASE),('rank_check.py',RANK)]:
    if hashlib.sha256((HERE/file).read_bytes()).hexdigest()!=sha:
        raise RuntimeError(file)
import rank_check as g
import certificate as c
from certificate import I, S, Z, check, r, mat, mul, adj, ix
for module in (g,c):
    check(Path(module.__file__).resolve()==HERE/(module.__name__+'.py'))

N = range(17)
# Three quark angles in degrees, s12^2, s13^2 and two splittings in eV^2.
FIXED = dict(q12='13.03481336699',q13='0.2428189672173',q23='2.780887091246',s12='0.2982616303186',s13='0.02271022919381',d21='7.38176089159e-5',d31='0.002511287008669')
D0 = '73.89998343717'  # origin of the cd shift, not a phase constraint
ANGLES = [r(FIXED[k]) for k in ('q12','q13','q23')]
P,Q = r(FIXED['s13']),r(FIXED['s12'])
DM = [r(0),r(FIXED['d21']),r(FIXED['d31'])]
CENTER = [x-sum(DM)/3 for x in DM]
NAMES = 'ru rd alpha beta b ce t cn ml mr'.split()
STARTS = ('1-44-3','1-52-0')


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
    z12,z13,z23,zd = [c.phase(x*pi/180) for x in ANGLES+[r(D0)]]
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
    one = quark+[r(0),r(0),sum(x*x for x in t),sum(x*x*x for x in t),
                 sum(x*y for x,y in zip(t,w)),sum(x*x*y for x,y in zip(t,w))]
    # A shift w in |V_cd|^2 at fixed CKM angles also changes (cs,td,ts)
    # by (-w,-w,+w), so all four quark moments are affine in w.
    slope = [(a[1]-a[2])*(b[0]-b[1])
             for a in (u,[x*x for x in u]) for b in (v,[x*x for x in v])]
    return one+one[4:]+[r(0)],slope+[r(0)]*6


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
    # On a root T has the exact prescribed spectrum. The last row
    # then evaluates the muon fraction of the heaviest neutrino state.
    Pmu = mul(g.shift(E,el),g.shift(E,tau))
    Pmu = mat(lambda i,j:Pmu[i][j]*(1/((mu-el)*(mu-tau))))
    a0,a1,a2 = [g.Dual(400*k) for k in CENTER]
    top = mul(g.shift(T,a0),g.shift(T,a1))
    mumix = g.trace(mul(Pmu,top))/((a2-a0)*(a2-a1))
    return left+[gc,gd,g.trace(T2),g.trace(mul(T2,T)),g.trace(mul(Pe,T)),g.trace(mul(Pe,T2)),mumix]


def branch(x):
    a,b = equations(x,0),equations(x,4)
    check(all((p.x-q.x).sig()==0 and (p.d[4]-q.d[0]).sig()==0 and
              (p.d[5]-q.d[1]).sig()==0 for p,q in zip(a,b)))
    return [p.x for p in a],[list(p.d[:4]+q.d) for p,q in zip(a,b)]


def value_and_jacobian(x):
    y,A = branch(x[:10])
    z,B = branch(x[:4]+x[10:16])
    # CKM traces depend only on the common variables. Compare the
    # independently constructed intervals, omit four redundant equations.
    check(all((p-q).sig()==0 for p,q in zip(y[:4],z[:4])))
    w = x[16]
    val = [p-h*w for p,h in zip(y,SLOPE)]+z[4:10]+[y[10]-z[10]]
    zeros = [r(0)]*6
    end = [a-b for a,b in zip(A[10][:4],B[10][:4])]
    jac = ([row+zeros+[-h] for row,h in zip(A,SLOPE)] +
           [row[:4]+zeros+row[4:]+[r(0)] for row in B[4:10]] +
           [end+A[10][4:]+[-b for b in B[10][4:]]+[r(0)]])
    check(len(val)==len(jac)==17 and all(len(row)==17 for row in jac))
    return val,jac


def inverse(jac):
    # Invert the midpoint exactly by elimination and round to any nearby
    # grid matrix R. The subsequent contraction test validates R itself.
    a = [[Fraction(mid(z).l,S) for z in row]+[Fraction(i==j) for j in N]
         for i,row in enumerate(jac)]
    for j in N:
        k = max(range(j,len(N)),key=lambda i:abs(a[i][j]))
        a[k],a[j] = a[j],a[k]
        v = a[j][j]
        a[j] = [z/v for z in a[j]]
        for i in N:
            if i!=j:
                w = a[i][j]
                a[i] = [y-w*z for y,z in zip(a[i],a[j])]
    return [[I(int(y*S),int(y*S)) for y in row[len(N):]] for row in a]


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
        if max(map(mag,dx))<r('1e-43').l:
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
    check(all((x-y).sig()==0 for x,y in zip(angles[:3],[ANGLES[0],ANGLES[2],ANGLES[1]])))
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
    chi,small,code = c.scores(angles+[Q,ang[1],P]+DM[1:])
    check(code_box and all(4*S<x.l<=x.h<10*S for x in (chi,small,code)))
    check(ce.sig()!=0 and b.h<0 and t.sig()!=0 and J.h<0)
    values = dict(s23=ang[1],chi_sided=chi,pull=pull,m1_meV=1000*lam[0].sqrt(),
                  delta_q=angles[3],chi_narrow=small,chi_code=code,
                  mbb_meV=1000*mee,delta_deg=c.hull(lo,hi),J=J,r1=r1,r2=r2,r3=t*r1)
    return dict(code_interior=code_box,**{k:v.ver() for k,v in values.items()})


def start_point(row):
    p,z = row['p'],row['root']
    check([r(k).l for k in p[8:]]==[S,S,-S,-S])
    check(r(z[3]).l==-S and r(z[2]).sig()!=0 and r(row['t']).sig()!=0)
    # Change from the negative sign of the imaginary charged solution to
    # the equivalent positive convention used by certificate.py.
    return [mid(r(p[0])/r('.428')),mid(r(p[1])/r('.0057')),r(p[2]),r(p[3]),
            r(z[4]),r(z[2]),-r(row['t']),r(p[5]),r(p[6]),r(p[7])]


def run_pair(x,goal,log):
    init,_ = value_and_jacobian(x)
    for count in (1,6):
        y = x
        try:
            for k in range(1,count+1):
                gk = goal if k==count else [mid(v+(w-v)*k/count) for v,w in zip(init,goal)]
                y = newton(y,gk,12)
                log.append([count,k,round(time.monotonic()-START,2)])
            cert,stats = certify(y,goal)
            result = []
            for key,box in zip(STARTS,[cert[:10],cert[:4]+cert[10:16]]):
                result.append(dict(id=key,box={k:v.ver() for k,v in zip(NAMES,box)},
                                   prediction=observables(box)))
            check(cert[2].l>0 and cert[5].h<0<cert[11].l and cert[6].h<0<cert[12].l)
            p,q = [a['prediction'] for a in result]
            def diff(k):
                return c.hull(*p[k])-c.hull(*q[k])
            check(all(diff(k).sig()==0 for k in ('s23','delta_q','chi_sided','chi_code','chi_narrow')))
            check(diff('delta_deg').h < -20*S)
            check(all(diff(k).sig()!=0 for k in ('J','mbb_meV','m1_meV')))
            return dict(results=result,steps=count,proof=stats,cd_shift=cert[16].ver())
        except ArithmeticError:
            log.append([count,k,traceback.format_exc()])
            if count==6:
                raise


def main():
    global SLOPE,START
    START = time.monotonic()
    check(len(sys.argv)==2)
    raw = Path(sys.argv[1]).read_bytes()
    check(hashlib.sha256(raw).hexdigest()==DATA)
    near = json.loads(raw,parse_float=str)
    step = near['steps'][-1]
    check(near['control'] and r(step['max_gap']).h<r('1e-5').l)
    rows = step['records']
    check(len(rows)==2 and all(4*S<r(z[key]).l<=r(z[key]).h<10*S for z in rows for key in ('chi','chi_articulo')))
    goal,SLOPE = targets()
    out = dict(data=DATA,base=BASE,rank=RANK,fixed=FIXED,qphase_origin=D0,results=[],errors={},path=[])
    try:
        x = []
        for key in STARTS:
            row, = [v for v in rows if v['id']==key]
            pt = start_point(row)
            if x:
                check(all((a-b).sig()==0 for a,b in zip(x[:4],pt[:4])))
                x.extend(pt[4:])
            else:
                x.extend(pt)
        out.update(run_pair(x+[r(0)],goal,out['path']))
    except (ArithmeticError,RuntimeError,ValueError):
        out['errors']['pair'] = traceback.format_exc()
    out.update(seconds=time.monotonic()-START,control=not out['errors'])
    print(json.dumps(out,indent=1))


if __name__=='__main__':
    signal.alarm(165)
    main()
