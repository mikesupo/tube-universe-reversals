#!/usr/bin/env python3
"""check_applications.py

Reproduces every number in the web-page section
"Where the same rule shows up: two illustrations"
for the research note "When the Stronger Pull Switches" (v3.2,
https://doi.org/10.5281/zenodo.25111913).

What this is
  Two invented examples of the note's fixed-floor sharing rule:
    1. a shared GPU cluster where teams have guaranteed minimums;
    2. water-filling of transmit power across frequency bands.
  In both, each changed site holds  length * max(level, floor)  and
  everything else rises and falls with one common level.

What this is not
  It is not evidence about any real scheduler or modem: the numbers are made
  up and nothing was measured. It is not part of the reviewed v3.2 deposit.
  It checks its own arithmetic, and that the number of lead changes in each
  example stays within the note's bounds (2k - 3 for k changed sites of any
  lengths, k - 2 when the changed sites have equal lengths).

Method
  All arithmetic is exact (fractions.Fraction). The common level is a
  piecewise-linear function of supply, so the difference between two set-ups
  is linear between corners. Lead changes are found from the corners, not
  from a grid, so none can be missed.

Usage
  python3 check_applications.py
  Exit status 0 if every number on the page is reproduced, 1 otherwise.
  Python 3.8 or later, standard library only.
"""
from fractions import Fraction as Fr
import math
import sys

FAILURES = []


def check(label, got, want):
    ok = got == want
    print(f"  [{'ok' if ok else 'FAIL'}] {label}: {got}" + ("" if ok else f"   (page says {want})"))
    if not ok:
        FAILURES.append(label)


def fmt(x, places):
    """Round a non-negative Fraction half up; print it with a fixed number of decimals."""
    scale = 10 ** places
    n = math.floor(x * scale + Fr(1, 2))
    return f"{n // scale}.{n % scale:0{places}d}"


def num(x):
    """Print an exact value the short way: 41, 72.5."""
    return str(x.numerator) if x.denominator == 1 else str(float(x))


def sign(x):
    return (x > 0) - (x < 0)


def held(level, shared, sites):
    """Total held at a common level: shared*level + sum(length * max(level, floor))."""
    return shared * level + sum(L * max(level, floor) for L, floor in sites)


def level_at(supply, shared, sites):
    """The common level at which the system holds exactly `supply`."""
    floors = sorted({floor for _, floor in sites})
    lowest = floors[0]
    if supply < held(lowest, shared, sites):
        if shared == 0:
            raise ValueError("supply is below what the floors alone hold")
        return lowest - (held(lowest, shared, sites) - supply) / shared
    for lo, hi in zip(floors, floors[1:] + [None]):
        if hi is None or supply <= held(hi, shared, sites):
            slope = shared + sum(L for L, floor in sites if floor <= lo)
            return lo + (supply - held(lo, shared, sites)) / slope


def stretches(shared, A, B):
    """Stretches of supply on which one set-up strictly leads.

    Returns [(supply_from, supply_to, s)], s = +1 where A has the higher common
    level and -1 where B has. The two levels are piecewise linear in supply with
    corners where a level meets a floor, so their difference is linear between
    consecutive corners and every zero is either a corner or one interpolated root.
    """
    assert [L for L, _ in A] == [L for L, _ in B], "same sites, same lengths, same order"
    assert sum(L * f for L, f in A) == sum(L * f for L, f in B), "equal totals held at the floors"

    def diff(S):
        return level_at(S, shared, A) - level_at(S, shared, B)

    corners = sorted({held(floor, shared, X) for X in (A, B) for _, floor in X})
    if shared == 0:
        start = max(min(held(floor, shared, X) for _, floor in X) for X in (A, B))
        corners = [S for S in corners if S >= start]
    assert diff(corners[0]) == 0 and diff(corners[-1]) == 0, "set-ups tie outside the corners"

    zeros = []
    for S0, S1 in zip(corners, corners[1:]):
        d0, d1 = diff(S0), diff(S1)
        if d0 == 0:
            zeros.append(S0)
        if sign(d0) * sign(d1) < 0:
            zeros.append(S0 + (S1 - S0) * d0 / (d0 - d1))
    zeros.append(corners[-1])
    zeros = sorted(set(zeros))

    out = []
    for z0, z1 in zip(zeros, zeros[1:]):
        s = sign(diff((z0 + z1) / 2))
        if s:
            out.append((z0, z1, s))
    return out


def lead_changes(found):
    """Supplies at which the strict lead passes from one set-up to the other."""
    return [a[1] for a, b in zip(found, found[1:]) if a[2] != b[2]]


def bound(A, B):
    """(k, most lead changes the note allows) for the sites whose floors differ."""
    changed = [L for (L, a), (_, b) in zip(A, B) if a != b]
    k = len(changed)
    return k, (k - 2 if len(set(changed)) == 1 else 2 * k - 3)


def describe(found, name_a, name_b, shift=0):
    return "; ".join(
        f"{name_a if s > 0 else name_b} {num(lo - shift)} to {num(hi - shift)}" for lo, hi, s in found
    )


def cluster():
    print("1. A shared GPU cluster")
    shared = 6  # shares held by everyone else
    # (shares, guaranteed GPUs per share): big team first, small team second
    plan_a = [(3, Fr(9)), (1, Fr(2))]
    plan_b = [(3, Fr(5)), (1, Fr(14))]
    check("Plan A guarantees (big, small)", [int(L * f) for L, f in plan_a], [27, 2])
    check("Plan B guarantees (big, small)", [int(L * f) for L, f in plan_b], [15, 14])
    check("total guaranteed, A and B", [int(sum(L * f for L, f in p)) for p in (plan_a, plan_b)], [29, 29])
    for size, want_a, want_b in ((Fr(60), "28.3", "30.7"), (Fr(145, 2), "39.0", "39.0"), (Fr(100), "60.0", "57.3")):
        got = [fmt(shared * level_at(size, shared, p), 1) for p in (plan_a, plan_b)]
        check(f"{num(size)} GPUs: left for everyone else, A and B", got, [want_a, want_b])
    found = stretches(shared, plan_a, plan_b)
    check("which plan leaves more for everyone else", describe(found, "Plan A", "Plan B"),
          "Plan B 41 to 72.5; Plan A 72.5 to 140")
    k, most = bound(plan_a, plan_b)
    check("teams changed, switches allowed, switches found", [k, most, len(lead_changes(found))], [2, 1, 1])

    print("   Equal-share variant (both teams hold 2 shares)")
    plan_a2 = [(2, Fr(9)), (2, Fr(2))]
    plan_b2 = [(2, Fr(5)), (2, Fr(6))]
    check("guarantees, first plan and second plan",
          [[int(L * f) for L, f in p] for p in (plan_a2, plan_b2)], [[18, 4], [10, 12]])
    found2 = stretches(shared, plan_a2, plan_b2)
    check("which plan leaves more for everyone else", describe(found2, "first plan", "second plan"),
          "second plan 34 to 90")
    k2, most2 = bound(plan_a2, plan_b2)
    check("teams changed, switches allowed, switches found", [k2, most2, len(lead_changes(found2))], [2, 0, 0])


def water_filling():
    print("2. Water-filling on a broadband line")
    # (band width, noise): six clean bands, then the wide band, then the narrow band
    clean = [(1, Fr(1))] * 6
    cond_a = clean + [(3, Fr(9)), (1, Fr(2))]
    cond_b = clean + [(3, Fr(5)), (1, Fr(14))]
    noise = [int(sum(L * f for L, f in c)) for c in (cond_a, cond_b)]
    check("total noise, A and B", noise, [35, 35])
    # power budget P fills to the level where sum(width * max(level - noise, 0)) = P,
    # which is the level where the system "holds" P + total noise
    for power, want_a, want_b in ((Fr(20), "3.00", "3.33"), (Fr(75, 2), "5.50", "5.50"), (Fr(60), "8.50", "8.00")):
        got = [fmt(level_at(power + noise[0], 0, c) - 1, 2) for c in (cond_a, cond_b)]
        check(f"budget {num(power)}: power into each clean band, A and B", got, [want_a, want_b])
    found = stretches(0, cond_a, cond_b)
    check("which condition puts more power into the clean bands",
          describe(found, "Condition A", "Condition B", shift=noise[0]),
          "Condition B 6 to 37.5; Condition A 37.5 to 105")
    k, most = bound(cond_a, cond_b)
    check("bands changed, switches allowed, switches found", [k, most, len(lead_changes(found))], [2, 1, 1])


def backwards():
    print("3. Reading the bound backwards")
    for seen in (1, 2, 3, 4):
        k = 2
        while 2 * k - 3 < seen:
            k += 1
        if seen == 2:
            check("2 lead changes seen -> at least this many sites differ", k, 3)
        else:
            print(f"  [info] {seen} lead change(s) seen -> at least {k} sites differ")


def main():
    cluster()
    water_filling()
    backwards()
    print()
    if FAILURES:
        print(f"FAIL: {len(FAILURES)} number(s) differ from the page")
        return 1
    print("PASS: every number on the page is reproduced")
    return 0


if __name__ == "__main__":
    sys.exit(main())
