"""Outward rational checks for the two lepton bounds, standard library only.
The analytic steps, in particular the triangle and Cauchy inequalities, are
specified in the text. No scan and no fitted texture are used in this test.
"""
from pathlib import Path
import hashlib
import json
import signal
import time
import traceback

HERE = Path(__file__).resolve().parent
BASE = 'bbbec2031ed1260cc75fd62c896b4a9de4425538022a9e0bcf9574de46b26eb0'
if hashlib.sha256((HERE/'certificate.py').read_bytes()).hexdigest()!=BASE:
    raise RuntimeError('certificate version')
import certificate as c
from certificate import check, r, hull
check(Path(c.__file__).resolve()==HERE/'certificate.py')


def lt(a,b):
    check(r(a).h<r(b).l)


def at_most(a,b):
    check(r(a).h<=r(b).l)


def sq(z):
    return r(z)*r(z)


def root(z):
    return r(z).sqrt()


def charged():
    # Chen, then the two-loop input table. Magnitudes, either overall sign.
    for e,m,t in (c.values('2.70341e-6 .000570705 .009702'),
                  c.values('.0000026599007008654544 .0005603441974552218 .009518486294907664')):
        lt(m/t,'.059')
        lt(m/t,sq('.244'))
        lt(e/t,'.00028')
        lt(e/t,sq('.017'))
        lt(e/m,sq('.069'))
        lt(e/m,'.0048')


def normal():
    q,p = hull('.2908','.3164'),hull('.02135','.02363')
    R = hull('.438','.504')
    D,H = hull('.000072313','.000075445'),hull('.002455','.002563')
    # The envelope includes the code and both printed width conventions.
    for interval,mu,width in [(q,'.3036','.0064'),(p,'.02249','.00057'),
                              (R,'.470','.016'),(D,'7.388e-5','7.8e-7'),
                              (D,'7.3879e-5','7.83e-7'),(H,'.002509','2.7e-5')]:
        check(interval.l<=(r(mu)-2*r(width)).l and (r(mu)+2*r(width)).h<=interval.h)
    at_most(r('.470')+2*r('.017'),'.504')
    lt('.438',r('.470')-2*r('.014'))
    for d in ('7.388e-5','7.3879e-5'):
        G = root(root(r(d)/r('.002509')))*root(r('.3036')*(1-r('.02249')))-root('.02249')
        lt('.0756',G)
    K = r('.420')
    lt(root(root(D/H)),K)
    lt(root(root((D+sq('1e-7'))/H)),K)
    gradients = [K*root(1-p)/(2*root(q)),K*root(q)/(2*root(1-p))+1/(2*root(p)),
                 K*root(q*(1-p))/(4*D),K*root(q*(1-p))/(4*H)]
    limits = c.values('.00248 .00203 .00064 .00065')
    for grad,width,limit in zip(gradients,c.values('.0064 .00057 7.83e-7 2.7e-5'),limits):
        lt(grad*width,limit)
    lt(sum(sq(x) for x in limits),sq('.00334'))
    at_most('.06892',r('.0756')-2*r('.00334'))
    lt('.25',root(q*R)-root((1-q)*(1-R)*p))
    lt(root(q*(1-R))+root((1-q)*R*p),'.52')
    lt('.169',r('.25')*root(1-sq('.08'))-r('.08'))
    lt(r('.244')*r('.60')+r('.017'),'.169')
    lt('.0085',root(D))
    lt('.049',root(H))
    B,m = r('.000046'),r('1e-7')
    lt(B,(r('.0085')*sq('.08')-m)/(1+sq(K)))
    lt(m/root(r('.049')*B),'.000067')
    at_most(m*460,B)
    lt(K*(m/B)/(1+root(1-m/B)),'.00046')
    e = r('.000067')+r('.00046')
    low = r('.06892')-e
    lt(root(1-p)+K*root(q*p),'1.026')
    lt(K*root(1-q),'.354')
    lt(sq('.354')*R,sq('1.026')*(1-R))
    lt(r('1.026')*root('.504')+r('.354')*root('.496')+e,'.980')
    lt(1+sq('.000067')+sq(K+r('.00046')),'1.177')
    lt(r('.94')*sq('.980')+r('.06')*r('1.177'),sq('.987'))
    high = r('.069')*r('.987')
    lt(high,low)
    return dict(e_lower=low.ver(),e_upper=high.ver(),margin=(low-high).ver())


def inverted():
    # A rectangle containing the individual IO projections of both
    # NuFIT 6.1 tables. H is |Delta m^2_32|, unlike the NO convention.
    q,p,lo,hi,D,H = c.values('.330 .0245 .437 .590 .000079 .002420')
    eps,beta = c.values('.0048 .060')
    lt(root(1+D/(H-D)),'1.018')
    lt(r('1.018')/r('2.018'),sq('.711'))
    lt('.808',root((1-q)*(1-p)))
    lt(root(1-sq('.808')),'.590')
    lt(sq('.14')+beta*(sq('.14')+eps),'.0211')
    lt('.711',r('.808')*root('.9789')-r('.590')*root('.0211'))
    lt('.632',root((1-hi)*(1-p)))
    lt(root(1-sq('.632')),'.775')
    lt(root(p),'.157')
    lt(root(hi),'.769')
    lt(root(1-lo),'.751')
    for h,ratio,ct,st,w3 in [c.values('.14 .080 .962 .273 .396'),
                              c.values('.24 .0655 .968 .249 .418')]:
        lt(eps,sq(h))
        lt(beta*(sq(h)+sq(eps))/(sq(h)-eps),ratio)
        lt(sq(ct),1/(1+ratio))
        lt(ratio/(1+ratio),sq(st))
        lt(w3,ct*r('.632')-st*r('.775'))
    lt(r('.157')+r('.769')*r('.24')+r('.751')*root(beta*(sq('.24')+eps)),'.389')
    lt('.389','.396')
    lower = sq('.418')/(1-sq('.418'))
    lt('.211',lower)
    lt('.010',r('.211')*root(H-D))
    total = r('.010')+root(H-D+sq('.010'))+root(H+sq('.010'))
    lt('.109',total)
    upper = eps*beta/(sq('.24')-eps)
    lt(upper,'.00546')
    return dict(m3_over_m1_lower=lower.ver(),sum_eV_lower=total.ver(),Ae_ratio_upper=upper.ver())


if __name__=='__main__':
    signal.alarm(20)
    start = time.monotonic()
    out = dict(base=BASE,control=False)
    try:
        charged()
        out['NO'] = normal()
        out['IO'] = inverted()
        out['control'] = True
    except Exception:
        out['error'] = traceback.format_exc()
    out.update(seconds=time.monotonic()-start)
    print(json.dumps(out,indent=2))
