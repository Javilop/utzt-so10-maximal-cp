"""NuFIT 6.1 NO. Same-quark-class pair. Use the atmospheric.py grid reader.
Arguments: certificate result JSON, expected SHA256 and NuFIT directory.
"""
from pathlib import Path
from fractions import Fraction as F
import hashlib, io, json, lzma, signal, sys

HERE = Path(__file__).resolve().parent
if hashlib.sha256((HERE/'atmospheric.py').read_bytes()).hexdigest()!='2e6abd07fd456222934c2659b136204a3cff5a372bb6ffb4e9ff08b66d43fc1a':
    raise ValueError('reader')
import atmospheric as a
from certificate import check, hull

def wider_table(path,tag):
    name = 'v61.release-TB'+tag+'-NO.txt.xz'
    data = a.checked(path,name)
    mode = None
    triple, single = {}, {}
    with lzma.open(io.BytesIO(data),'rt',encoding='ascii') as f:
        for line in f:
            if line.startswith('#'):
                mode = (line.split()+[''])[1]
                continue
            if not line.strip():
                continue
            if mode=='T23/DMA/DCP' and line.startswith((' 0.460 ',' 0.465 ',' 0.470 ',' 0.475 ',' 0.480 ',' 0.485 ',' 0.490 ',' 0.495 ')):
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
    check(len(triple)==8*11*73 and len(single)==73)
    if tag=='off':
        check(single[(90,)]==F('11.18137') and triple[460,2505,75]==F('26.45085'))
    else:
        check(single[(-90,)]==F('2.718917') and triple[465,2510,140]==F('15.87131'))
    return triple,single

def main():
    signal.alarm(40)
    check(Path(a.__file__).resolve()==HERE/'atmospheric.py')
    check(len(sys.argv)==4)
    raw = Path(sys.argv[1]).read_bytes()
    check(hashlib.sha256(raw).hexdigest()==sys.argv[2])
    rec = json.loads(raw)
    check(rec['control'] and [x['id'] for x in rec['results']]==['1-44-3','1-52-0'])
    check(interpolate_control())
    d = F(rec['fixed']['d31'])*10**6
    records = {}
    for flag in ('off','yes'):
        three,one = wider_table(Path(sys.argv[3]),flag)
        view = {}
        for case in rec['results']:
            row = case['prediction']
            check(row['code_interior'] and hull(*row['J']).h<0)
            s = tuple(F(x)*1000 for x in row['s23'])
            p = tuple(F(x)-360 for x in row['delta_deg'])
            check(-180<p[0]<p[1]<0)
            view[case['id']] = dict(phase=a.interpolate(one,[p]),joint=a.interpolate(three,[s,(d,d),p]))
        records[flag] = view
    print(json.dumps(dict(control=True,certificate=sys.argv[2],tables=records),indent=1))

def interpolate_control():
    return a.interpolate({(0,):F(0),(5,):F(1),(10,):F(0)},[(F(2),F(7))])[
        'micro_interpolated']==[400000,1000000]

if __name__=='__main__':
    main()
