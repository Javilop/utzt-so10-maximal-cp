"""Numerical cross-check of the deposited tables and point evaluations.
Run with no arguments in the review tree or pass the upstream checkout and
the points JSON, in this order. The upstream Python file is imported only
after checking the three SHA-256 digests. No optimizer, MPI, pickle or network.
"""
import hashlib
import importlib.util
import io
import json
import math
from pathlib import Path
import signal
import sys
import time
import zipfile
import numpy as np

START = time.monotonic()
HERE = Path(__file__).resolve().parent
REV = '5895de5e1a34de49df43df7e4ccbb7198ef87c29'
DIGEST = {
    'Code/so10_scan.py':'fb5a2afa5d418aa84ff5fe598fa4bbdfa1a291563569a55713c5926bb21a32fd',
    'Data/optimized_good_mm.dat':'77c58b8ef2eb1d827a6bb4e0985cdf1d686c69baf7db7c05e75850268358f525',
    'Data/optimized_good_mp.dat':'762d87bc65e880a92e995fe25c1ba795ca3cebdbc0094933c1d1cfae5cbd742f',
    'testigos.json':'6401a4d42ab7653e7226686d15f4996839164b918f3168d02aab78713b002a40'
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def inputs():
    names = list(DIGEST)[:3]
    if len(sys.argv)==3:
        root = Path(sys.argv[1])
        src = root/names[0]
        blobs = {k:(root/k).read_bytes() for k in names}
        points = Path(sys.argv[2])
    elif len(sys.argv)==1:
        src = HERE/'referencia/so10_scan.py'
        points = HERE/'revision_01/testigos.json'
        with zipfile.ZipFile(HERE.parents[1]/'common/biblioteca/original/UTZT_SO10_5895de5e.zip') as archive:
            blobs = {k:archive.read('UTZT_SO10-'+REV+'/'+k) for k in names}
    else:
        raise ValueError('expected zero or two arguments')
    blobs['testigos.json'] = points.read_bytes()
    for k,data in blobs.items():
        require(hashlib.sha256(data).hexdigest()==DIGEST[k],k)
    require(blobs[names[0]]==src.read_bytes(),'source')
    spec = importlib.util.spec_from_file_location('so10_scan',src)
    so = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = so
    spec.loader.exec_module(so)
    tables = [np.loadtxt(io.BytesIO(blobs[k]),skiprows=1) for k in names[1:]]
    return so,tables,json.loads(blobs['testigos.json'])


def vector(a,xi):
    ru,rd,alpha,beta,t,cn,ml,mr = (float(a[k]) for k in ('ru','rd','alpha','beta','t','cn','ml','mr'))
    u = math.sqrt(2.54e-6*.00137/ru)
    d = a['sign'][2]*math.sqrt(6.56e-6*.000124/rd)
    z = complex(u-t*d*math.cos(alpha),-t*d*math.sin(alpha))
    phid = (alpha-math.atan2(z.imag,z.real)) % math.pi
    return [ru*.428,rd*.0057,math.remainder(alpha,math.tau),math.remainder(beta,math.tau),
            phid,cn,ml,mr,*a['sign'][:2],a['sign'][3],xi]


def witnesses(so,data):
    results = {}
    bounds = np.vstack((so.STAGE1_DEFAULT_BOUNDS,so.BOUNDS_MODEL))
    for label,a in data.items():
        both = []
        for xi in (-1,1):
            p = vector(a,xi)
            ev = so.best_evaluation(p)
            require(ev is not None, label)
            v = np.array(so.phy_from_evaluation(ev))
            require(np.isfinite(v).all(),label)
            both.append(v)
            if xi==-1:
                inside = all(l<=x<=h for (l,h),x in zip(bounds,p[:8]))
                results[label] = dict(input=p,inside=bool(inside),predictions=v.tolist(),
                       root=[ev.r1,ev.r2,ev.ce],chi_quark=ev.chi_ckm,
                       chi_angle=ev.chi_pmns,chi_mass=ev.chi_v)
        np.testing.assert_allclose(*both,atol=1.e-7,rtol=1.e-7)
        require(results[label]['inside']==(label not in ('C','D')),label)
    for label,chi,delta in [('A',.729701536,89.99999089),('B',4.18768906,269.99999027)]:
        row = results[label]['predictions']
        np.testing.assert_allclose([row[0],row[6]],[chi,delta],atol=1.e-6,rtol=0.)
    return results


def tables_check(so,tables):
    cols = [0,12,13,14,15,16,17]
    a,b = tables
    require(a.shape==b.shape==(21135,22),'shape')
    require(np.array_equal(a[:,cols],b[:,cols]),'paired predictions')
    unique = np.unique(a[:,cols],axis=0)
    require(len(unique)==21135,'unique')
    info = {}
    for cut in (4,10):
        sub = unique[unique[:,0]<cut]
        ang = sub[:,-1]
        info[cut] = dict(n=len(ang),left90=float(max(ang[ang<90])),right90=float(min(ang[ang>90])),
                       nearest270=float(min(abs(ang-270))),above250=int(sum(ang>250)),
                       inside85to95=int(sum((ang>=85)&(ang<=95))),
                       min_chi=float(min(sub[:,0])))
    require(info[4]['n']==4992 and info[4]['inside85to95']==0,('phase gap',info[4]))
    # Evaluate each stored root, including ones omitted by the root generator.
    mx = np.zeros(7)
    err = 0.
    first = None
    blocked = 0
    for table in tables:
        for i,row in enumerate(table):
            args = np.r_[row[1:9],row[18:]]
            ctx = so.build_context(args)
            r1,r2,ce = row[9:12]
            if abs(ce)>=100:
                blocked += 1
                if first is None:
                    first = [i,float(ce),len(so.solve_internal_params(ctx))]
            ev = so.evaluate_solution(ctx,row[9:12])
            raw = np.array(so.phy_from_evaluation(ev))
            gap = abs(raw-row[cols])
            gap[3:5] /= row[14:16]  # 0-based columns MN1, MN3
            mx = np.maximum(mx,gap)
            Ye = ((r2+3)*ctx.yd.real-4*r1*ctx.yu.real)/(r2-1)+1j*ce*ctx.yd.imag
            masses = np.sort(abs(np.linalg.eigvalsh(Ye)))
            dev = max(abs(masses/[so.EBF,so.MUBF,so.TAUBF]-1))
            require(np.isfinite(dev),'charged masses')
            err = max(err,dev)
    return dict(cuts=info,checked=len(a)+len(b),max_error=mx.tolist(),
                heavy_errors_relative=True,charged_relative=float(err),ce100=blocked,first=first)


def timeout(signum,frame):
    raise TimeoutError('120 s limit')


if __name__=='__main__':
    signal.signal(signal.SIGALRM,timeout)
    signal.alarm(120)
    out = dict(revision=REV,digests=DIGEST,python=sys.version,numpy=np.__version__,control=False)
    try:
        so,tables,points = inputs()
        out['points'] = witnesses(so,points)
        out['tables'] = r = tables_check(so,tables)
        require(r['ce100']==32280 and r['charged_relative']<1.e-9,('filter or charged masses',r['ce100'],r['charged_relative']))
        require(max(r['max_error'])<1.e-5 and np.isfinite(r['max_error']).all(),('deposited values',r['max_error']))
        out['control'] = True
    except Exception:
        import traceback
        out['error'] = traceback.format_exc()
    out['seconds'] = time.monotonic()-START
    print(json.dumps(out,indent=2,allow_nan=False))
