"""NuFIT 6.1 NO atmospheric profiles at six UTZT solutions. Standard library.

Arguments: package root (with results/ and data/), NuFIT directory.
Inputs fixed by SHA-256. No download. No new fit or combined chi-square.
Bounds refer to multilinear interpolation of the published decimal tables.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import hashlib
import io
import json
import lzma
import math
import signal
import sys

HERE = Path(__file__).resolve().parent
SHA = {
    'profile_certificate.py': 'fc9f13c976631bbdaa3bb616808f1d2522bb6db5da88feaa21823b5abb17ab94',
    'results/targets_rest.json': 'fca049da262e157c79c7b9544c868a135cc44a5097ac355cd8e60e3fa1ada906',
    'results/crossings.json': 'd298aa9f5c99e8720f3c5dcf01c7125a8752cd967d7a34110ea2578f3f40b0e0',
    'results/equal.json': '89271b97c3364ca376368e9ed6791dbeb7676680240be954df7a81b624b98124',
    'v61.release-TBoff-NO.txt.xz': '58b113927c13f55925558e1ef0a598b357a237cde5c466b9f660cc08569970f6',
    'v61.release-TByes-NO.txt.xz': 'c74bd6df84297a8429cd3b9e1239751cd0762756f1ec0c2a31248d78570b26e4',
}

def checked(folder, key):
    raw = (folder/key).read_bytes()
    if hashlib.sha256(raw).hexdigest() != SHA[key]:
        raise ValueError(key)
    return raw

checked(HERE, 'profile_certificate.py')
import profile_certificate as pc
from certificate import check, hull, r
check(Path(pc.__file__).resolve() == HERE/'profile_certificate.py')
SHA['data/profile.jsonl'] = pc.DATA

def inputs(root):
    # Axes below are 1000 sin^2(theta23), 10^6 dm31^2/eV^2, signed degrees.
    def box(s, d, p):
        return [tuple(F(v)*m for v in x) for m,x in zip((1000,10**6,1),(s,d,p))]
    def read(name):
        obj = json.loads(checked(root,'results/'+name+'.json'))
        check(obj['control'])
        return obj
    out = {}
    ab = read('crossings')
    for k,phi in [('A',90), ('B',-90)]:
        row = ab[k]['crossing']
        check(hull(*row['J']).sig()*phi > 0 and hull(*row['X']).sig()==0)
        out[k] = box(row['s23'],row['d31'],[phi]*2)
    same = read('equal')
    for rec in same['results']:
        row = rec['prediction']
        check(row['code_interior'])
        out['pair_'+rec['id']] = box(row['s23'],[same['fixed']['d31']]*2,row['delta_deg'])
    # Recompute only the two missing observables at the archived mL enclosures.
    by_id = {z['id']:z for z in read('targets_rest')['results']}
    rows = (json.loads(l,parse_float=str) for l in checked(root,'data/profile.jsonl').splitlines())
    selected = {'1-44-3':220,'1-50-0':250}
    for ref in rows:
        k = ref['id']
        if k not in selected:
            continue
        a = ref['testigo']
        e = by_id[k]['exact']
        phi = selected[k]
        check(by_id[k]['kind']=='fase' and F(by_id[k]['target'])==phi and e['code_interior'])
        p = [r(a[t]) for t in ('ru','rd','alpha','beta','t','cn','ml','mr')]
        p[4] = -p[4]
        q = pc.quarks(p,*a['sign'][:2])
        b,ce,ml = [hull(*e[name]) for name in ('b','ce','mL')]
        ev = pc.evaluate(p,q,b,ce,pc.c.ckm(q,p[4]),ml)
        check([v.ver() for v in pc.scores(ev,r(1))]==[e[u] for u in ('sided','narrow','code')])
        check(ev['J'].ver()==e['J'] and ev['X'].ver()==e['X'])
        # mix() returns the three lepton probabilities in order 12, 23, 13.
        out[k] = box(ev['obs'][5].ver(),ev['obs'][8].ver(),[phi-360]*2)
    check(set(out)=={'A','B','pair_1-28-14','pair_1-14-4',*selected})
    return out

def knots(l,h):
    check(l<=h)
    return sorted({l,h,*range(math.ceil(l/5)*5,math.floor(h/5)*5+1,5)})

def weights(v):
    j = math.floor(v/5)*5
    a = F(v-j)/5
    return [(j,1-a),(j+5,a)] if a else [(j,F(1))]

def interpolate(data, bounds):
    # On a box, a multi-affine function attains its extrema at vertices.
    # Split the box at all intervening knots first. No extrapolation.
    seen, ans = set(), []
    for arg in product(*(knots(*b) for b in bounds)):
        total = mass = F(0)
        for t in product(*(weights(F(x)) for x in arg)):
            node, factors = zip(*t)
            w = math.prod(factors)
            check(w>0)
            total += w*data[node]
            mass += w
            seen.add(node)
        check(mass==1)
        ans.append(total)
    def span(values):
        return [math.floor(min(values)*10**6),math.ceil(max(values)*10**6)]
    return dict(nodes=len(seen),micro_vertex=span([data[k] for k in seen]),
                micro_interpolated=span(ans))

def table(path,tag):
    name = 'v61.release-TB'+tag+'-NO.txt.xz'
    data = checked(path,name)
    mode = None
    triple, single = {}, {}
    with lzma.open(io.BytesIO(data),'rt',encoding='ascii') as f:
        for line in f:
            if line.startswith('#'):
                mode = (line.split()+[''])[1]
                continue
            if not line.strip():
                continue
            if mode=='T23/DMA/DCP' and line.startswith((' 0.460 ',' 0.465 ',' 0.470 ',' 0.475 ',' 0.480 ')):
                u,d,p,y = line.split()
                if not '+2.480'<=d<='+2.530':
                    continue
                key = (F(u)*1000,F(d)*1000,int(p))
                check(key not in triple)
                triple[key] = F(y)
            if mode=='DCP':
                p,y = line.split()
                check((int(p),) not in single)
                single[(int(p),)] = F(y)
    check(len(triple)==5*11*73 and len(single)==73)
    if tag=='off':
        check(single[(90,)]==F('11.18137') and triple[460,2505,75]==F('26.45085'))
    else:
        check(single[(-90,)]==F('2.718917') and triple[465,2510,140]==F('15.87131'))
    return triple,single

def main():
    signal.alarm(45)
    check(len(sys.argv)==3)
    boxes = inputs(Path(sys.argv[1]))
    # Control across a knot. The interpolated maximum is internal.
    check(interpolate({(0,):F(0),(5,):F(1),(10,):F(0)},[(F(2),F(7))])[
        'micro_interpolated']==[400000,1000000])
    records = {}
    for tag in ('off','yes'):
        three,one = table(Path(sys.argv[2]),tag)
        view = {}
        for label,bounds in boxes.items():
            entry = dict(phase=interpolate(one,bounds[2:]),joint=interpolate(three,bounds))
            if label.startswith('pair_'):
                l,h = bounds[1]
                band = [bounds[0],(l*F('.9905'),h*F('1.0095')),bounds[2]]
                entry['scaled_joint'] = interpolate(three,band)
            view[label] = entry
        records[tag] = view
    print(json.dumps(dict(control=True,sha256=SHA,axes=boxes,profiles=records),
                     default=str,indent=1))

if __name__=='__main__':
    main()
