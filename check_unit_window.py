"""Independent exact checks for v3.1, using Python's standard library.

All stocks use H(z) = z, passive pull T(z) = 1-z. The measured order is read
from the two inverse curves in supply coordinates. Between consecutive inverse
knots the difference is affine. No numerical step size or dead band is used.
"""
from fractions import Fraction as Q
from itertools import groupby, product
from collections import Counter

def inverse_points(lengths, amounts):
    """Return all (stock,density) vertices, or None for a failed start."""
    def stock(z):
        return z + sum(max(w*z, a) for w, a in zip(lengths, amounts))
    if stock(Q(1)) != 1+sum(lengths):
        return None
    z_values = {Q(0), Q(1)} | {Q(a, w) for w, a in zip(lengths, amounts)}
    return [(stock(z), z) for z in sorted(z_values)]

def inverse(points, supply):
    for (s0,z0), (s1,z1) in zip(points, points[1:]):
        if s0 <= supply <= s1:
            return z0+(supply-s0)*(z1-z0)/(s1-s0)
    raise ValueError("Supply is outside the common range")

def observe(lengths, amounts_a, amounts_b):
    a, b = [inverse_points(lengths, f) for f in (amounts_a, amounts_b)]
    if a is None or b is None:
        return "inadmissible"
    if a[0] != b[0] or a[-1] != b[-1]:
        raise ValueError("Unmatched endpoint")
    leaders = []
    for s in sorted({p[0] for p in a+b}):
        diff = inverse(b,s)-inverse(a,s)
        if diff:
            leaders.append("A" if diff > 0 else "B")
    return "".join(c for c,_ in groupby(leaders)) or "tie"

def predict(x,y,u,v,d):
    if x < u+d or y < v+d:
        return "inadmissible"
    if x*v <= y*u:
        return "A"
    if x*(v+d) >= y*(u+d):
        return "B"
    return "BA"

def require(a,b,context):
    if a != b:
        raise AssertionError((context, a, b))

counts = Counter()
edges = Counter()
for x,y,u,v,d in product(range(1,13),range(1,13),range(1,6),range(1,6),range(1,6)):
    if u >= v:
        continue
    observed = observe((x,y), (u+d,v), (u,v+d))
    require(observed, predict(x,y,u,v,d), (x,y,u,v,d))
    counts[observed] += 1
    if observed == "inadmissible":
        continue
    if x == u+d and observed == "BA":
        edges["included capacity endpoint"] += 1
    if x*v == y*u:
        edges["lower ratio equality"] += 1
    if x*(v+d) == y*(u+d):
        edges["upper ratio equality"] += 1
require(len(edges), 3, "all edge cases covered")
print("Rational grid, increasing supply |",sum(counts.values()),"total")
for name in sorted(counts):
    print(name,counts[name])
for name in sorted(edges):
    print(name,edges[name])
swaps = 0
for c in range(1,13):
    for a,b in product(range(1,c+1),repeat=2):
        if a == b:
            continue
        require(observe((c,c),(a,b),(b,a)), "tie", (c,a,b))
        swaps += 1
print("Pure swaps |",swaps,"ties")
# Convert the listed minima to amounts, multiplying the third entry by 2.
L = (1,1,2)
a = tuple(Q(w*n,8) for w,n in zip(L,(2,2,6)))
b = tuple(Q(w*n,8) for w,n in zip(L,(1,7,4)))
require(observe(L,a,b), "BAB", "fixed 1,1,2")
def gap(z):
    return sum(max(w*z,i)-max(w*z,j) for w,i,j in zip(L,a,b))
gaps = [gap(Q(z,8)) for z in (2,4,6)]
require(gaps,[Q(-1,8),Q(1,8),Q(-1,8)],"exact differences")
print("Fixed (1,1,2) | BAB | inventory gaps", *(str(g) for g in gaps))
print("PASS | 0 disagreements")
