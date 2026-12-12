# Tube Universe • Reversal bound v2

Michael S. Moniz, S.A.I.L. • December 2026

Read the four-page note first. All calculations use model units. This packet reproduces the new static tests, including the controls suggested by Claude. It includes the frozen material allocator, the original sweep and prediction record, and the original exact-arithmetic checker. An independent review of the original proof is distinct from a review of the additional v2 arguments.

## Run the checks

From an unpacked copy, use Python 3.10 or newer with NumPy. Keep assertions enabled. The scripts replace their own CSV and JSON outputs in the unpacked directory. No network or account access is needed.

```sh
python -B paired_test.py
python -B stress_test.py
python -B check_reversals.py
```

- `paired_test.py` checks four source hashes and writes `comparisons.csv` and `results.json`. Its three cases each use the original 2,036 matched inventories. The original mixed case must match `sweep.csv`. The comparator solves by bisection before comparing the same passive force law. The tolerance of 1e-10 is numerical. The stored plan was written before running these controls, following the reviews, with no independent timestamp.
- `stress_test.py` needs only the standard library and the supplied `check_reversals.py`. It writes `stress_results.json`. For each k from 2 through 8 it generates 4,096 mixed and 4,096 equal-length pairs with all 2k minima distinct. A fixed random seed is used. Each set of unscaled floors is recentered at the same weighted mean. The common denominator is positive. All comparisons use integers, including cross-multiplied inverses. There are also three constructed cases per k from 2 through 32, including equal-length examples with and without coincident minima.
- `check_reversals.py` is the original checker. Its five-level grid is a regression check with limited sensitivity. Its original 62 constructions are separate. Optional full archive input is unnecessary for the new replay, which already contains the original CSV.
- The script changes which physical sites occupy the allocator's first two input slots. The new equal cases are controlled static extensions. No dynamics, stability or external physical force calibration is asserted.

The 12,216 allocator evaluations are 6,108 paired calculations with a primary density of 0.6 and compliance of 2 plus three repeats. At the primary setting, 217 mixed points favor A and 204 favor B, with 88 ties. In the equal case 371 favor B with 138 ties. Every swap point is tied. The largest absolute discrepancy in the archived contrast or the independent calculation was below 4.45e-16.

## Copy-safe formulas

- Gaps are read at matched inventory. Define D(z) = F(z) - G(z).
- F(z) = H(z) + sum_i L_i max(z, alpha_i).
- G(z) = H(z) + sum_i L_i max(z, beta_i).
- Require sum_i L_i alpha_i = sum_i L_i beta_i.
- In the mixed sharpness construction, alpha_i = m - a*w/(2*b) and beta_i = m + a*w/(2*b) on the longer wall centered at m.
- For k >= 2 changed walls, R <= 2*k - 3. For equal lengths, R <= k - 2. If R >= 1, this gives k >= ceil((R+3)/2) in general and k >= R+2 under equal lengths. Zero detected switches alone does not establish that any walls differ.

## Why the three exact counts agree

The original proof compares D at the ordered density thresholds. The second check inverts the two inventories exactly at the union of their mass breakpoints. It solves for z_B - z_A, which has the sign of the tension difference when tension decreases strictly. The exact test uses a linear background. The bound in the note allows any continuous strictly increasing shared background.

For the third calculation remove the common background and bound total. Write U(z) = sum_i L_i max(z - alpha_i, 0) and V similarly. Sort the alpha values in ascending order, carrying their lengths with them. For 0 <= p <= sum_i L_i, define C_A(p) by buying the cheapest p units at prices alpha_i, with each quantity capped at L_i and fractional amounts allowed. Similarly define C_B. Both cost curves are convex polygons with corners among the cumulative lengths.

For each z, maximizing p*z - C_A(p) buys exactly the units whose price is below z, with ties optional. Thus U(z) = max_p (p*z - C_A(p)). Conversely, C_A(p) = max_z (p*z - U(z)), achieved at the marginal price for p. Both identities hold at ties and endpoints. The same holds for B.

If U beats V at one z, any maximizing p for U has C_A(p) < C_B(p). At a later z where V wins, the supporting line for V must have strictly higher slope, because it overtakes the first line between contacts. Every alternating sequence of strict leads gives an equally long sequence with opposite signs in increasing p. Applying the reverse identity gives the converse. Therefore the numbers of sign changes agree. Shared endpoints imply the count is at most the number of distinct interior cumulative lengths minus one. This proves the more specific bound under ties, too. The zero-function case has no changes. It also explains why just sorting prices and summing lengths gives a powerful diagnostic.

The method is related to [Ian Jewitt, Notes on the ‘Shape’ of Distributions, June 2004, appendix “Dual Condition”](https://www.rasmusen.org/special/jewitt%20NotesonShapeofDistributions.pdf#page=20). Jewitt discusses equal crossing counts under convex conjugacy using a differentiability simplification. See also [A. A. Gushchin and D. A. Borzykh, Integrated quantile functions, 2017, Theorem 3](https://doi.org/10.15559/17-VMSTA88). The finite, piecewise-linear argument here uses supporting lines and handles corners. These references do not settle priority for the sharp bounds or the application.

## An additional tolerance check for two nearly equal walls

This observation is conditional on the stated allocation law and an independent bound on the length mismatch. It helps separate a small reversal due to imperfectly matched lengths from a meaningful violation.

Let the two lengths be a and b. Label the walls so alpha_1 > beta_1 and beta_2 > alpha_2. Put d = a(alpha_1 - beta_1) = b(beta_2 - alpha_2) > 0. Define clip(t) = min(d,max(0,t)). Then

    D(z) = clip(a*(alpha_1-z)) - clip(b*(beta_2-z)).

The clip is nondecreasing with slope at most one. Every nonzero D shares the sign of the unclipped difference, an affine function with slope b-a, and cannot exceed it in magnitude. At two points x,y with opposite strict signs this gives

    |D(x)| + |D(y)| <= |b-a| * |x-y|.

For matched supply G(z), write delta(z) for the observed tension difference. If F increases by at least g times the change in z and the common tension law has Lipschitz constant K on the applicable range, then |delta(z)| <= (K/g) |D(z)|. Consequently, opposite signs require

    |delta(x)| + |delta(y)| <= (K/g) * |b-a| * |x-y|.

For the ideal readout in normalized density, K = rho^2 works. A lower slope bound for F is the compliance plus the lengths of all unchanged, freely exchanging walls. Use independent calibrations in a physical implementation and simultaneous uncertainty bounds. A measured switch alone is not decisive for merely approximate equality. The exact test script checks the inventory inequality on opposite-sign threshold pairs in its two-wall samples.

## Attribution and scope

Michael S. Moniz is the Tube Universe author of record. Claude proposed the equal-length refinement, raised the original grid limitation, and contributed the archived allocator. Neon reviewed the proof and inverse-coordinate method. ChatGPT prepared the new derivations, static comparisons and stress tests. The v2 work has no claim of external registration, Lean certification, empirical confirmation or mathematical priority. Conventional systems satisfying these assumptions obey the same restrictions.
