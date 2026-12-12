"""S.A.I.L. • Michael S. Moniz, Tube Universe. Analysis and code by ChatGPT.

Checks for the paper proof in "How often can the stronger pull switch?".
Run with Python 3.10 or later. No packages or internet are required.
Optionally pass the path to Tube_Universe_Five_Wall_Replay.zip to check its CSV.
Finite tests are separate from the proof for arbitrarily many walls.
"""
from bisect import bisect_right
from collections import defaultdict
import csv
from fractions import Fraction as Q
from itertools import combinations, product
import io
import math
import sys
from zipfile import ZipFile


def sign(x):
    return (x > 0) - (x < 0)


def changes(sequence):
    nonzero = [value for value in sequence if value]
    return sum(x != y for x, y in zip(nonzero, nonzero[1:]))


def inventory(lengths, floors, z, background=1):
    return background*z + sum(l*max(z,p) for l,p in zip(lengths,floors))


def inverse(points, m):
    # Interpolate z(M) over two adjacent breakpoints. Return a rational as
    # numerator and positive denominator, using no floating-point divisions.
    masses, levels = points
    i = min(len(masses)-2, bisect_right(masses, m)-1)
    assert 0 <= i and masses[i] <= m <= masses[i+1]
    d = masses[i+1]-masses[i]
    return (d*levels[i] + (m-masses[i])*(levels[i+1]-levels[i]), d)


def compare_by_inversion(left, right):
    # The sign of decreasing T(z_A) minus T(z_B) is the sign of z_B - z_A.
    # z_A and z_B are affine between successive *mass* breakpoints. This check
    # uses the inverse curves independently of the proof in density coordinates.
    assert left[0][0] == right[0][0] and left[0][-1] == right[0][-1]
    signs = []
    for m in sorted(set(left[0]+right[0])):
        za, da = inverse(left, m)
        zb, db = inverse(right, m)
        signs.append(sign(zb*da-za*db))
    return changes(signs)


def exact_grid(k):
    # Every labelled length vector in {1,2}^k. Floors use the five integer
    # levels 0..4 in units of 1/4. Keep unordered pairs of preparations
    # with equal total bound amount and every coordinate changed.
    count = maximum = 0
    for lengths in product((1,2), repeat=k):
        classes = defaultdict(list)
        for floors in product(range(5), repeat=k):
            levels = sorted({0,4,*floors})
            masses = [inventory(lengths,floors,z) for z in levels]
            classes[masses[0]].append((floors,(masses,levels)))
        for group in classes.values():
            for (a, left),(b, right) in combinations(group,2):
                if any(x == y for x,y in zip(a,b)):
                    continue
                count += 1
                got = compare_by_inversion(left,right)
                assert got <= 2*k-3, (lengths,a,b,got)
                maximum = max(maximum,got)
    print(f'k={k}: {count} exact pairs, largest grid count {maximum}, bound {2*k-3}')
    return count


def extreme_case(lengths):
    # The first wall is strictly shorter than each of the others.
    n = len(lengths)-1
    lo, hi = Q(1,10), Q(9,10)
    w = (hi-lo)/n
    a, b = [hi], [lo]
    for i, length in enumerate(lengths[1:]):
        mid = lo + (i+Q(1,2))*w
        half = w*Q(lengths[0],2*length)
        a.append(mid-half)
        b.append(mid+half)
    def curve(floors):
        levels = sorted({Q(0),Q(1),*floors})
        return [inventory(lengths,floors,z) for z in levels],levels
    assert compare_by_inversion(curve(a),curve(b)) == 2*n-1
    for j in range(1,2*n):
        z = lo + w*j/2
        assert inventory(lengths,a,z) == inventory(lengths,b,z)


def archived_geometry(zip_path=None):
    # Primary compliance 2. Three changing floors extend the original allocator.
    a, b = 4-4/math.sqrt(3), 4/math.sqrt(3)
    for k in (2,3):
        lengths = [a]+[b]*(k-1)
        w = 0.8/(k-1)
        x = [.9]+[.1+(i+.5-a/(2*b))*w for i in range(k-1)]
        y = [.1]+[.1+(i+.5+a/(2*b))*w for i in range(k-1)]
        total = a+4*b+2
        background = (5-k)*b+2
        roots = []
        for j in range(1,2*k-2):
            z = 0.1 + j*w/2
            mass = inventory(lengths,x,z,background)
            assert abs(mass-inventory(lengths,y,z,background)) < 1e-12
            roots.append(1-mass/total)
        print('k =',k,'withdrawal crossings',sorted(roots))
    if zip_path is None:
        return
    with ZipFile(zip_path) as zf:
        rows = list(csv.DictReader(io.StringIO(zf.read('sweep.csv').decode())))
    observed = defaultdict(list)
    for row in rows:
        rho, v, f = (float(row[k]) for k in ('rho','v','fraction'))
        s = a+4*b+v
        cross, end = .5-.4*a/s, .9-1.6/s
        if f <= .1+1e-12 or f >= end-1e-12 or abs(f-cross) <= 1e-12:
            expected = 0
        else:
            expected = 1 if f < cross else -1
        delta = float(row['delta'])
        actual = sign(delta) if abs(delta) > 1e-12 else 0
        assert actual == expected, (rho,v,f,expected,actual)
        observed[(rho,v)].append((f,actual))
    assert len(rows)==2036 and len(observed)==4
    for series in observed.values():
        assert changes(t for _,t in sorted(series)) == 1
    print('All 2,036 archived signs match. One reversal in each of four settings.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    print('Total exact pairs',sum(exact_grid(k) for k in (2,3,4)))
    for k in range(2,33):
        extreme_case([1]+[2]*(k-1))
        extreme_case([3]+list(range(4,k+3)))
    print('All 62 rational constructions attained the bound for k = 2 through 32.')
    archived_geometry(sys.argv[1] if len(sys.argv)>1 else None)
