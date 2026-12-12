"""S.A.I.L. • Michael S. Moniz. Static paired controls by ChatGPT.
Run with Python 3 and NumPy. All inputs and outputs stay in this directory.
"""
from pathlib import Path
from types import SimpleNamespace
from collections import defaultdict
import math, csv, json, hashlib

ROOT = Path(__file__).resolve().parent
for path, digest in {
    'test_plan.md': '3b1a59ad9db6a794de6634be07188b91e0cb7799d37307260c8826c3d02ee556',
    'material_v3_1.py': '168e0b1e6b007144034a24becc099b1cfb795e055a6e9ce361b70903a8f23a69',
    'sweep.csv': '15f5f5a072882713036bca1af00e50bdaf6af1726d427d7326cbde3b5a771e1d',
    'prediction.md': '1dc2cf3e3388772175c8b7c54a7e1864f7dc2a07013c5ead41b1c41dc6063901'
}.items():
    if hashlib.sha256((ROOT/path).read_bytes()).hexdigest()!=digest:
        raise ValueError(f'Unexpected bytes for {path}')
from material_v3_1 import material_v3_1

A = 4-4/math.sqrt(3)
B = 4/math.sqrt(3)
LENGTHS = (A,B,B,B,B)
TOL = 1e-10
EXPECTED = {'mixed':['A','B'], 'equal':['B'], 'swap':[]}


def independent(floors,v,mass):
    # Independent bisection in site order, without the binding-slot permutation.
    low, high = 0., mass/v
    for _ in range(70):
        c = (low+high)/2
        target = v*(.1+c) + sum(max(l*c,d) for l,d in zip(LENGTHS,floors))
        if target > mass:
            high = c
        else:
            low = c
    return (low+high)/2


def read(rho,v,f,label,arm,errors):
    original = label=='mixed'
    first = 0 if original else 2
    sites = [first,1,2-first,3,4]
    if label=='swap':
        x = (1+.4*A, 1-.4*A)
        if arm=='B':
            x = x[::-1]
    else:
        x = (.9*A, .5*B-.4*A) if arm=='A' else (.1*A,.5*B+.4*A)
    amounts = [rho*y for y in x]
    floors = [0.]*5
    for wall, bound in zip(sites,amounts):
        floors[wall] = bound
    mass = .1*v + (1-f)*rho*(sum(LENGTHS)+v)
    p = SimpleNamespace(M=mass, eform=.1, Vbath=v, beta=1.)
    w,mu,water,meta = material_v3_1([LENGTHS[i] for i in sites],amounts,p)
    c = float(w[sites.index(4)])/B
    t = 1+4/9-.5*c*c
    other = independent(floors,v,mass)
    errors['level'].append(abs(other-c))
    errors['tension'].append(abs((1+4/9-.5*other*other)-t))
    errors['material'].append(abs(sum(w)+water-mass))
    errors['bound'].append(abs(sum(amounts)-2*rho))
    return t,c,amounts,1+4/9-.5*other*other


def main():
    errors=defaultdict(list)
    rows=[]
    groups=defaultdict(list)
    with (ROOT/'sweep.csv').open() as handle:
        for ref in csv.DictReader(handle):
            rho,v,f=[float(ref[key]) for key in ('rho','v','fraction')]
            for label in EXPECTED:
                ta,ca,ma,ia=read(rho,v,f,label,'A',errors)
                tb,cb,mb,ib=read(rho,v,f,label,'B',errors)
                delta=ta-tb
                errors['transfer'].append(abs(ma[0]-mb[0]-.8*A*rho))
                errors['bisection_delta'].append(abs(delta-(ia-ib)))
                if label=='mixed':
                    errors['archive'].append(abs(delta-float(ref['delta'])))
                    xstar=.5-.4*A/(sum(LENGTHS)+v)
                    if (delta>TOL and f>=xstar) or (delta < -TOL and f<=xstar):
                        raise AssertionError(('sign',label,f))
                    if ref['probe']=='crossing':
                        errors['crossing'].append(abs(delta))
                winner='A' if delta>TOL else 'B' if delta < -TOL else 'tie'
                row=dict(case=label,rho=rho,v=v,f=f,probe=ref['probe'],
                         T_A=ta,T_B=tb,delta=delta,winner=winner,c_A=ca,c_B=cb,
                         bound_A1=ma[0],bound_A2=ma[1],bound_B1=mb[0],bound_B2=mb[1])
                rows.append(row)
                groups[label,rho,v].append(row)
    observed=[]
    for (label,rho,v),series in groups.items():
        seq=[]
        for row in sorted(series,key=lambda z:z['f']):
            s=row['winner']
            if s!='tie' and (not seq or seq[-1]!=s):
                seq.append(s)
        if seq!=EXPECTED[label] or len(series)!=509:
            raise AssertionError((label,rho,v,seq,len(series)))
        observed.append(dict(case=label,rho=rho,v=v,n=len(series),sequence=seq,
                        changes=max(0,len(seq)-1),A=sum(r['winner']=='A' for r in series),
                        B=sum(r['winner']=='B' for r in series),
                        ties=sum(r['winner']=='tie' for r in series),
                        minimum=min(r['delta'] for r in series),
                        maximum=max(r['delta'] for r in series)))
    maxima={k:float(max(vals)) for k,vals in errors.items()}
    if len(observed)!=12 or max(maxima.values())>TOL:
        raise AssertionError((maxima,len(observed)))
    out=dict(n_pairs=len(rows),evaluations=2*len(rows),tolerance=TOL,
             max_errors=maxima,settings=observed)
    with (ROOT/'comparisons.csv').open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
    (ROOT/'results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out,indent=2))

if __name__=='__main__':
    main()
