"""Numerical, fixed-scale sensitivity test of the two maximal phases.

Start only from A and B. Use only the two-loop table.
Change the charged spectra and CKM targets together.
Keep the five neutrino data of the reference narrow statistic. Each score is
a diagonal diagnostic on that input table. No confidence level or exclusion.
"""
import hashlib
import json
from pathlib import Path
import signal
import sys
import time
import traceback
import numpy as np
from scipy.optimize import least_squares

HERE = Path(__file__).resolve().parent
BASE = 'bbbec2031ed1260cc75fd62c896b4a9de4425538022a9e0bcf9574de46b26eb0'
DATA = '66f4604c328f5ce4f2e3a57d625aef4399025f9c045c339e17ad1d5177804dfb'
if hashlib.sha256((HERE/'certificate.py').read_bytes()).hexdigest()!=BASE:
    raise RuntimeError('certificate.py version')
import certificate as c
if Path(c.__file__).resolve()!=HERE/'certificate.py':
    raise RuntimeError('certificate.py location')

ORDER = ('yu','yc','yt','yd','ys','yb','ye','ymu','ytau')
OLD = np.array([2.54e-6,.00137,.428,6.56e-6,.000124,.0057,2.70341e-6,.000570705,.009702])
CKM = np.deg2rad([13.028,2.783,.2408,69.16])
SIG = np.deg2rad([.034,.034,.0074,3.09])
NU = np.array([.3036,.470,.02249,7.388e-5,2.509e-3])
NS = np.array([.0064,.014,.00057,7.8e-7,2.5e-5])
TARGET = {'A': np.pi/2, 'B': -np.pi/2}
FAIL = (ArithmeticError,ValueError,np.linalg.LinAlgError)


def require(ok,what):
    if not ok:
        raise ArithmeticError(what)


def texture(y,x,eta):
    u,v,w = y
    a = w*x
    b = np.sqrt((a+eta*u)*(a-eta*v)*(w-a)/a)
    f = np.sqrt(u*v*w/a)
    return np.array([[0,f,0],[f,w+eta*(v-u)-a,b],[0,b,a]],dtype=complex)


def ordered(h):
    eig,V = np.linalg.eigh(h)
    index = np.argsort(abs(eig))
    return eig[index],V[:,index]


def angles(v):
    p = abs(v[0,2])**2
    q,r = abs(v[0,1])**2/(1-p),abs(v[1,2])**2/(1-p)
    j = (v[0,0]*v[1,1]*np.conj(v[1,0]*v[0,1])).imag
    X = abs(v[1,0])**2-q*(1-r)-(1-q)*r*p
    Y = 2*j/(1-p)
    require(min(p,q,r)>0 and max(p,q,r)<1,'probabilities')
    return np.array([q,r,p]),np.arctan2(Y,X),j


def charged(U,D,W,ell,anchor,sign):
    # V=V0+b V1. Polynomial coefficients run from constant to cubic.
    tr = np.trace(U)
    v0 = (sum(ell)/tr)*U
    v1 = D-(np.trace(D)/tr)*U
    h = np.array([ell@ell-np.sum(v0*v0),-2*np.sum(v0*v1),-np.sum(v1*v1)])/np.sum(W*W)
    v12 = [v0[0,1],v1[0,1]]
    poly = np.convolve([v0[2,2],v1[2,2]],np.convolve(v12,v12)+W[0,1]**2*h)
    poly[0] += np.prod(ell)
    roots = [z.real for z in np.roots(poly[::-1]) if abs(z.imag)<1.e-10]
    require(len(roots)>0,'charged cubic')
    b = min(roots,key=lambda z:abs(z-anchor))
    require(abs(b-anchor)<.35 and b<0,'charged root lost')
    a = (sum(ell)-b*np.trace(D))/tr
    ce = sign*np.sqrt(np.polyval(h[::-1],b))
    require(0<abs(ce)<100,'ce outside window')
    return b,ce,a,a*U+b*D+1j*ce*W


def evaluate(x,y,label,anchor):
    ru,rd,alpha,beta,t,cn,ml,mr = x
    eta,sign = c.WINDOW[label][:2]
    u,d = texture(y[:3],ru,eta),texture(y[3:6],rd,1)
    for i,angle in enumerate([alpha,beta-alpha]):
        j = i+1
        e = np.exp(1j*angle)
        z = u[i,j]-t*d[i,j]*e
        z /= abs(z)
        u[i,j] *= z
        d[i,j] *= z*e.conjugate()
        u[j,i],d[j,i] = np.conj(u[i,j]),np.conj(d[i,j])
    U,D,W = u.real,d.real,d.imag
    require(np.max(abs(u.imag-t*W))<1.e-12,'imaginary part')
    up,Vu = ordered(u)
    down,Vd = ordered(d)
    s,delta_q,_ = angles(Vu.conj().T@Vd)
    ell = y[6:]*[1.,-1.,1.]
    b,ce,a,E = charged(U,D,W,ell,anchor,sign)
    lepton,Ve = ordered(E)
    deviation = max(abs(np.r_[up,down,lepton]/(y*np.array([-eta,eta,1,-1,1,1,1,-1,1]))-1))
    require(deviation<2.e-7,'charged spectra')
    r1,r2 = -a/(b-1),1+4/(b-1)
    F = (U-D/r1)/(r2-1)
    N = U-4*r2*F+1j*cn*W/r1
    M = ml*F-mr*N@np.linalg.solve(F,N.T)
    require(np.max(abs(M-M.T))<1.e-10,'symmetric neutrino matrix')
    left,mass,_ = np.linalg.svd(M)
    p,phase,j = angles(Ve.conj().T@left[:,::-1])
    m1,m2,m3 = mass[::-1]
    obs = np.r_[np.arcsin(np.sqrt(s)),delta_q,p,m2**2-m1**2,m3**2-m1**2]
    require(np.all(np.isfinite(obs)) and delta_q>0,'finite observables and CKM phase')
    gap = np.angle(np.exp(1j*(phase-TARGET[label])))
    return obs,gap,dict(b=float(b),ce=float(ce),charged_error=float(deviation),
                        delta_deg=float(np.rad2deg(phase)%360),J=float(j),
                        m1_meV=float(1000*m1),mbb_meV=float(1000*abs(Ve[:,0].conj()@M@Ve[:,0].conj())),
                        phi_d=float(-np.angle(d[0,1])%np.pi))


def table(y,ckm,sigma):
    return y,np.r_[ckm,NU],np.r_[sigma,NS]


def record(x,label,anchor,inputs):
    y,z,sigma = inputs
    obs,gap,diag = evaluate(x,y,label,anchor)
    pulls = (obs-z)/sigma
    require(.0002<diag['phi_d']<np.pi-.0002 and .08<x[0]*y[2]<.58 and
            .0008<x[1]*y[5]<.012,'quark box')
    require(0<x[0]<1 and 0<x[1]<1 and
            .01<x[5]<15 and 12<x[6]<35 and .4<x[7]<1.7,'lepton box')
    return dict(x=x.tolist(),obs=obs.tolist(),pulls=pulls.tolist(),
                score=float(pulls@pulls),phase_gap=float(gap),**diag)


def old_point(label):
    x = np.array(list(map(float,c.POINTS[label].split())))
    _,_,lo,hi,l,h = c.WINDOW[label]
    x[6] = .5*(float(l)+float(h))
    x[2:4] = (x[2:4]+np.pi)%(2*np.pi)-np.pi
    rec = record(x,label,.5*(float(lo)+float(hi)),table(OLD,CKM,SIG))
    chi = {'A':.758626,'B':4.212203}[label]
    require(float(lo)<rec['b']<float(hi) and abs(rec['score']-chi)<3.e-6 and
            abs(rec['phase_gap'])<1.e-8,'old crossing '+label)
    return rec


def pilot(first,label,ref):
    yn = np.array([ref['y'][k] for k in ORDER])
    qn,sn = np.array(ref['ckm_rad']),np.array(ref['marginal_rad'])
    x,anchor = np.array(first['x']),first['b']
    steps = []
    calls = lost = 0
    def objective(p):
        nonlocal calls,lost
        calls += 1
        try:
            obs,gap,_ = evaluate(p,y,label,anchor)
            return np.r_[(obs-z)/sigma,weight*gap]
        except FAIL:
            lost += 1
            return np.full(10,1.e8)
    try:
        # One path in the inputs. Intermediate points only initialize the
        # next step. Tighten the phase constraint at the final boundary.
        for f,weight in [(.2,25),(.4,25),(.6,25),(.8,25),(1.,25),(1.,1000),(1.,1.e5)]:
            y,z,sigma = table((1-f)*OLD+f*yn,(1-f)*CKM+f*qn,(1-f)*SIG+f*sn)
            lo = [max(.08/y[2],.01),max(.0008/y[5],.05),-np.pi,-np.pi,.001,.01000001,12.000001,.40000001]
            hi = [.999999,.999999,np.pi,np.pi,2500.,14.999999,34.999999,1.69999999]
            require(max(abs(objective(x)))<1.e7,'lost initial root on this path')
            fit = least_squares(objective,x,bounds=(lo,hi),x_scale='jac',max_nfev=95,
                                ftol=1.e-10,xtol=1.e-12,gtol=1.e-10)
            x = fit.x
            rec = record(x,label,anchor,(y,z,sigma))
            anchor = rec['b']
            steps.append(dict(f=f,weight=weight,nfev=fit.nfev,status=fit.status,
                              active=fit.active_mask.tolist(),**rec))
        hit = rec['score']<10 and abs(rec['phase_gap'])<1.e-6
        return dict(steps=steps,calls=calls,lost=lost,
                    status='candidate' if hit else 'undetermined')
    except FAIL:
        return dict(steps=steps,calls=calls,lost=lost,status='undetermined',error=traceback.format_exc())


def main():
    np.seterr(divide='raise',invalid='raise',over='raise')
    require(len(sys.argv)==2,'one boundary file required')
    raw = Path(sys.argv[1]).read_bytes()
    require(hashlib.sha256(raw).hexdigest()==DATA,'boundary file')
    inp = json.loads(raw)
    require(inp['control'] and inp['scale_GeV']==2.e16,'boundary controls')
    old = {k:old_point(k) for k in TARGET}
    runs = {k:pilot(old[k],k,inp['two']) for k in TARGET}
    return dict(base=BASE,data=DATA,reference=old,order='two',runs=runs,control=True)


if __name__=='__main__':
    signal.alarm(90)
    start = time.monotonic()
    try:
        out = main()
    except Exception:
        out = dict(control=False,error=traceback.format_exc())
    out['seconds'] = time.monotonic()-start
    print(json.dumps(out,indent=2,allow_nan=False))
