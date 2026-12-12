"""Testing reversal counts. Michael S. Moniz / S.A.I.L. • checks by ChatGPT.
Integer arithmetic. Floors are numerators on a common positive scale.
"""
from collections import Counter
from itertools import accumulate
from pathlib import Path
import json, random
from check_reversals import inventory, compare_by_inversion, changes, sign

ROOT = Path(__file__).resolve().parent
SEED=20261211
COUNT=4096


def weighted_prefix(order, p):
    cost=0
    for floor,length in order:
        take=min(length,p)
        cost+=floor*take
        p-=take
        if p==0:
            break
    return cost


def audit(L,A,B,unit,h=1):
    k=len(L)
    assert len(A)==len(B)==k and all(a!=b for a,b in zip(A,B))
    assert min(A+B)>=0 and max(A+B)<=unit
    assert sum(l*(a-b) for l,a,b in zip(L,A,B))==0
    def direct(z):
        return inventory(L,A,z,h)-inventory(L,B,z,h)
    def curve(floors):
        zs=sorted({0,unit,*floors})
        return [inventory(L,floors,z,h) for z in zs],zs
    inv=compare_by_inversion(curve(A),curve(B))
    xs=sorted(set(A+B))
    values=[direct(z) for z in xs]
    level_count=changes(map(sign,values))
    order1,order2=sorted(zip(A,L)),sorted(zip(B,L))
    def breaks(order):
        return set(accumulate(l for (_,l) in order))-{sum(L)}
    pts=sorted(breaks(order1)|breaks(order2))
    rank_count=changes(sign(weighted_prefix(order1,p)-weighted_prefix(order2,p)) for p in pts)
    assert inv==level_count==rank_count, (L,A,B,inv,level_count,rank_count)
    assert inv<=max(0,len(pts)-1)<=2*k-3
    if len(set(L))==1:
        assert inv<=k-2
    if k==2:
        for i,x in enumerate(xs):
            for j in range(i+1,len(xs)):
                if values[i]*values[j] < 0:
                    assert abs(values[i]-values[j]) <= abs(L[0]-L[1])*(xs[j]-x)
    return inv,len(pts)


def make_case(rng,k,equal):
    L=[1]*k if equal else [rng.randint(1,12) for _ in range(k)]
    if not equal and len(set(L))==1:
        L[0]+=1
    W=sum(L)
    q=1000003
    # Center the two preparations separately at 1/2. No dependence on counts.
    scale=4*W*q
    def floors():
        x=[rng.randrange(q) for i in range(k)]
        weighted=sum(l*t for l,t in zip(L,x))
        return [scale//2+W*t-weighted for t in x]
    while True:
        A,B=floors(),floors()
        if len(set(A+B))==2*k:
            return L,A,B,scale,rng.randint(1,6)


def equal_case(k,split):
    # A unit jump at the start. Alternate double jumps, then return to zero.
    # In the split version insert a plateau of width one at each peak and trough.
    A,B=[1],[]
    cursor=1
    for i in range(1,k):
        cursor+=1 if i==1 else 2
        target=B if i%2 else A
        target.extend([cursor,cursor+split])
        cursor+=split
    cursor+=1
    (A if k%2==0 else B).append(cursor)
    return [1]*k,A,B,cursor+1


def mixed_case(k):
    n=k-1
    return [1]+[2]*n,[4*n+1]+[4*i-2 for i in range(1,n+1)], [1]+[4*i for i in range(1,n+1)],4*n+2


def main():
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled.')
    rng=random.Random(SEED)
    out=dict(seed=SEED,cases=[],constructions=[])
    for k in range(2,9):
        for equal in (False,True):
            counts=Counter()
            sharper=0
            for _ in range(COUNT):
                r,n=audit(*make_case(rng,k,equal))
                counts[r]+=1
                sharper+=n-1<2*k-3
            out['cases'].append(dict(k=k,equal=equal,n=COUNT,counts=dict(sorted(counts.items())),
                                    rank_ceiling_below_general=sharper))
    for k in range(2,33):
        for name,case,limit in [('equal',equal_case(k,0),k-2),
                                ('equal_distinct',equal_case(k,1),k-2),
                                ('mixed',mixed_case(k),2*k-3)]:
            count,rank=audit(*case)
            assert count==limit
            out['constructions'].append(dict(k=k,form=name,observed=count,rank_knots=rank))
    out['n_random']=sum(s['n'] for s in out['cases'])
    out['n_constructions']=len(out['constructions'])
    (ROOT/'stress_results.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out['n_random'],out['n_constructions'],sum(s['rank_ceiling_below_general'] for s in out['cases'] if not s['equal']))
    for item in out['cases']:
        print(item['k'],item['equal'],item['counts'])


if __name__=='__main__':
    main()
