"""Illustration for the four-changed-site extension, distinct from the v2 simulator.
Compute the two inverse inventory curves using high-precision decimal arithmetic.
This script writes the six-row illustration supplied with the research note.
"""
from decimal import Decimal as D, getcontext
from pathlib import Path
from itertools import accumulate
import csv

getcontext().prec = 65
eps = D('1e-54')
r = D(3).sqrt()-1
w = D(3).sqrt()/2
rho = D('0.6')
S = r+4+w
L = [r,D(1),D(1),D(1)]
A = [D(7)/8]+[(2*i+2-r)/8 for i in range(3)]
B = [D(1)/8]+[(2*i+2+r)/8 for i in range(3)]

def stock(thresholds,z):
    return (1+w)*z + sum(l*max(z,t) for l,t in zip(L,thresholds))

def curve(thresholds):
    return [(stock(thresholds,z),z) for z in sorted([D(0),*thresholds,D(1)])]

def invert(points,M):
    for (lower,z0),(upper,z1) in zip(points,points[1:]):
        if lower <= M <= upper:
            return z0+(M-lower)*(z1-z0)/(upper-lower)
    raise ValueError('Outside the common supply range')

def pull(z):
    return 1 + D(4)/9 - (rho*z)**2/2

def sign(value):
    return (value>eps) - (value < -eps)

def require(test):
    if not test:
        raise ArithmeticError('Check failed')

def cost(thresholds,p):
    total = D(0)
    for t,l in sorted(zip(thresholds,L)):
        take=min(l,p)
        total += t*take
        p -= take
    return total

a,b=curve(A),curve(B)
require(abs(a[0][0]-b[0][0]) < eps and abs(a[-1][0]-S) < eps and abs(b[-1][0]-S) < eps)
samples=sorted(A[1:]+B[1:])
rows=[]
for j,z in enumerate(samples):
    M=stock(B,z)
    other=invert(a,M)
    delta=stock(A,z)-M
    expected=(-1)**(j+1)*r*(1-r)/8
    contrast=pull(other)-pull(z)
    require(abs(delta-expected)<eps and abs(stock(A,other)-M)<eps)
    require(sign(contrast)==sign(expected))
    rows.append((1-M/S,z,other,delta,contrast,'A' if contrast>0 else 'B'))
# Cross-check the cumulative-length dual on all interior knots.
def knots(thresholds):
    return list(accumulate(l for _,l in sorted(zip(thresholds,L))))[:-1]
ps=sorted(knots(A)+knots(B))
dual=[sign(cost(A,p)-cost(B,p)) for p in ps]
require(dual == [1,-1,1,-1,1,-1])
rows.sort()
require(''.join(t[-1] for t in rows)=='ABABAB')
with Path(__file__).with_name('four_changed.csv').open('w',encoding='utf-8',newline='') as f:
    out=csv.writer(f,lineterminator='\n')
    out.writerow(['withdrawal_fraction','z_B','z_A','D_at_z_B','T_A_minus_T_B','leader'])
    for row in rows:
        out.writerow([*(format(v,'.16f') for v in row[:-1]),row[-1]])
print("PASS | density B A B A B A | cumulative length A B A B A B | withdrawal A B A B A B")
print("Construction only. One passive readout. The archived two-site code is unchanged.")
