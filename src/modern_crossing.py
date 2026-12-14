"""Verify the two archived vectors and bracket the 90 degree crossing only.

No optimizer or floating eigensystem. The printed decimals in the two-loop
record specify the high-scale inputs, not an enclosure of running errors.
"""
import hashlib
import json
from pathlib import Path
import signal
import sys
import time
import traceback

HERE = Path(__file__).resolve().parent
BASE = 'bbbec2031ed1260cc75fd62c896b4a9de4425538022a9e0bcf9574de46b26eb0'
PROF = 'fc9f13c976631bbdaa3bb616808f1d2522bb6db5da88feaa21823b5abb17ab94'
INPUT = '66f4604c328f5ce4f2e3a57d625aef4399025f9c045c339e17ad1d5177804dfb'
VECTORS = 'b6121d60f77074c66dead4831519ae8b9c47a17abb7367fc2b800237762995c8'
ORDER = ('yu','yc','yt','yd','ys','yb','ye','ymu','ytau')
for name,expected in [('certificate',BASE),('profile_certificate',PROF)]:
    if hashlib.sha256((HERE/(name+'.py')).read_bytes()).hexdigest()!=expected:
        raise RuntimeError(name)
import profile_certificate as g
import certificate as c
from certificate import check, r, S, mat, phase, template, bisect
for module in (g,c):
    check(Path(module.__file__).resolve()==HERE/(module.__name__+'.py'))


def record(path,digest):
    raw = Path(path).read_bytes()
    check(hashlib.sha256(raw).hexdigest()==digest)
    data = json.loads(raw,parse_float=str)
    check(data['control'])
    return data


def matrices(x,y,eta):
    ru,rd,al,be,t = x[:5]
    U,du = template(y[:3],ru,eta)
    D,dd = template(y[3:6],rd,1)
    W = mat(lambda i,j:r(0))
    for i,angle in enumerate([al,be-al]):
        j = i+1
        e = phase(angle)
        z = e*(-t*D[i][j])+U[i][j]
        z = z*(1/z.sq().sqrt())
        v = z*e.bar()*D[i][j]
        W[i][j],W[j][i] = v.y,-v.y
        D[i][j] = D[j][i] = v.x
        U[i][j] = U[j][i] = z.x*U[i][j]
    return U,D,W,du,dd,[y[6],-y[7],y[8]]


def interior(x,y,q,ce,ml):
    ru,rd,al,be,t,cn,_,mr = x
    check(0<ru.l<=ru.h<S and 0<rd.l<=rd.h<S)
    check(all(0<g.absmax(k)<c.PI.l for k in (al,be)))
    check(r('.08').h<(ru*y[2]).l and (ru*y[2]).h<r('.58').l)
    check(r('.0008').h<(rd*y[5]).l and (rd*y[5]).h<r('.012').l)
    v,d = q[2][0][1],q[1][0][1]
    check((v*v/(d*d+v*v)).l>r('4e-8').h and g.absmax(ce)<100*S)
    check(r('.01').h<cn.l<=cn.h<15*S and t.sig()!=0)
    check(12*S<ml.l<=ml.h<35*S and r('.4').h<mr.l<=mr.h<r('1.7').l)


def diagnose(label,row,table):
    x = list(map(r,row['x']))
    y = [r(table['y'][k]) for k in ORDER]
    eta,sign = c.WINDOW[label][:2]
    q = matrices(x,y,eta)
    b,ce,slope = g.solve(q,r(row['b']),sign)
    ang = c.ckm(q,x[4])
    central = list(map(r,table['ckm_rad']))+c.values('.3036 .470 .02249 7.388e-5 .002509')
    widths = list(map(r,table['marginal_rad']))+c.values('.0064 .014 .00057 7.8e-7 2.5e-5')
    def at(ml):
        return g.evaluate(x,q,b,ce,ang,ml)
    def summary(ev):
        obs = [a*c.PI/180 for a in ev['obs'][:4]]+ev['obs'][4:]
        pulls = [(a-d)/s for a,d,s in zip(obs,central,widths)]
        return obs,pulls,sum(z*z for z in pulls)
    interior(x,y,q,ce,x[6])
    start = at(x[6])
    obs,pulls,score = summary(start)
    check(len(obs)==len(row['obs'])==9)
    check(max(g.absmax(a/r(d)-1) for a,d in zip(obs,row['obs']))<r('1e-8').l)
    check(g.absmax(score-r(row['score']))<r('1e-7').l)
    check(g.absmax(ce-r(row['ce']))<r('1e-8').l)
    check(g.absmax(start['mbb']-r(row['mbb_meV']))<r('1e-8').l)
    # At phase target + gap the ratio X/Y = -tan(gap) for either sign of J.
    z = phase(r(row['phase_gap']))
    check(start['J'].sig()==eta and g.absmax(start['X']/start['Y']+z.y/z.x)<r('1e-8').l)
    out = dict(b=b.ver(),ce=ce.ver(),slope=slope.ver(),initial_score=score.ver(),
               initial_obs=[v.ver() for v in obs],initial_pulls=[v.ver() for v in pulls],
               initial_J=start['J'].ver(),initial_mbb_meV=start['mbb'].ver())
    if label=='B':
        check(score.l>10*S)
        return out
    # Keep seven coordinates fixed. Only mL moves, by at most 1e-7 eV.
    h = r('1e-7')
    ml = bisect(lambda u:at(u)['X'],x[6]-h,x[6]+h,76)
    check(ml.h-ml.l<r('1e-26').l)
    left,right = [at(c.I(k,k))['X'] for k in (ml.l,ml.h)]
    check(left.sig()*right.sig()==-1)
    interior(x,y,q,ce,ml)
    box = at(ml)
    obs,pulls,score = summary(box)
    check(box['X'].sig()==0 and box['J'].l>0 and 4*S<score.l<=score.h<10*S)
    out['crossing'] = dict(mL=ml.ver(),left_X=left.ver(),right_X=right.ver(),
                           J=box['J'].ver(),m1_meV=box['m1'].ver(),mbb_meV=box['mbb'].ver(),
                           score=score.ver(),pulls=[z.ver() for z in pulls],
                           obs=[z.ver() for z in obs])
    return out


if __name__=='__main__':
    signal.alarm(60)
    start_time = time.monotonic()
    out = dict(base=BASE,profile=PROF,boundary=INPUT,vectors=VECTORS,control=False)
    try:
        check(len(sys.argv)==3)
        table = record(sys.argv[1],INPUT)['two']
        data = record(sys.argv[2],VECTORS)
        check(data['data']==INPUT and data['order']=='two')
        for label in ('A','B'):
            out[label] = diagnose(label,data['runs'][label]['steps'][-1],table)
        out['control'] = True
    except Exception:
        out['error'] = traceback.format_exc()
    out.update(seconds=time.monotonic()-start_time)
    print(json.dumps(out,indent=2))
