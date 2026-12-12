"""Check the complete archived sweep from the closed-form intervals, with no allocator calls."""
from collections import Counter
import csv
from decimal import Decimal as D, getcontext
from pathlib import Path

getcontext().prec = 50
r = D(3).sqrt()-1
b = 4/D(3).sqrt()
u, v, d = r/10, (5-4*r)/10, 8*r/10
# This tolerance is in withdrawal f, to identify a recorded floating-point endpoint.
# It is unrelated to the simulation's force threshold or to an experimental uncertainty.
endpoint = D("1e-14")

def predict(arm, compliance, f):
    total = r + 4 + compliance/b
    if arm == "swap":
        return "tie"
    if arm == "mixed":
        start = D("0.1")
        stop = 1 - (u+v+d+(total-r-1)/10)/total
        switch = D("0.5") - 2*r/(5*total)
        if abs(f-switch) <= endpoint:
            return "tie"
        winner = "A" if f < switch else "B"
    elif arm == "equal":
        start = 1-(v+d)
        stop = 1-(u+v+d+(total-2)*u)/total
        winner = "B"
    else:
        raise ValueError(arm)
    return winner if start+endpoint < f < stop-endpoint else "tie"

root = Path(__file__).resolve().parent
tally = Counter()
groups = Counter()
errors = []
with (root/"v2_reference"/"comparisons.csv").open(encoding="utf-8", newline="") as f:
    for row in csv.DictReader(f):
        group = (row["case"], row["rho"], row["v"])
        answer = predict(group[0], D(group[2]), D(row["f"]))
        tally[group[0],answer] += 1
        groups[group] += 1
        if answer != row["winner"]:
            errors.append((group, row["f"], answer, row["winner"]))
if len(groups) != 12 or set(groups.values()) != {509}:
    raise SystemExit("Unexpected number of settings or samples.")
for arm in ("mixed", "equal", "swap"):
    print(arm, *[f"{label} {tally[arm,label]}" for label in ["A", "B", "tie"]])
print(sum(groups.values()), "samples |", len(errors), "disagreements")
if errors:
    raise SystemExit(str(errors[:10]))
