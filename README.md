# Tube Universe • Reversals in a shared reservoir

**Michael S. Moniz | Solo Artificial Intelligence Laboratory | December 11, 2026 | Research note v3.2**

Read **Tube_Universe_Reversal_Bound_v3.2.pdf** first. Pages 1–2 cover the two-wall experiment. Page 3 separates the archived simulator from an extension to four changed sites. Page 4 covers the finite crossing result and the limits of the proof.

The mathematics applies to ordinary shared reservoirs with the same rules. **The calculations give no evidence for a cosmological interpretation.** Numerical agreement is a consistency check. No claim of physical verification, external preregistration or mathematical priority is made.

## Which review covered which version

- **Neon (Gemini)** supplied the original Lean blueprint. Neon’s later audit of v3 identified the missing unit-density constraint, pure-swap gap and (1, 1, 2) counterexample. They were addressed in v3.1. The original blueprint is preserved as **review/gemini-code-1797040300761.txt**. It intentionally contains proof placeholders. It is reference text and is never compiled.
- **Claude (Fable 5.2)** separately audited v3, including the same unit-density constraint. The supplied report in **review/tube-universe-lean-audit-2026-12-11.md** discusses that earlier version. Claude reports a clean-cache run using prebuilt mathlib modules, a successful 26-declaration audit, two mutation checks and a numerical replay. Claude supplied **ClaudeChecks.lean**. That file is preserved byte for byte. It also compiled here against v3, v3.1 and this revision.
- **This revision** responds to Claude’s findings. The reviewer reports are evidence about v3. Neither reviewer has signed off on the new proofs. The original v2 packet remains unpacked under **v2_reference/** for reproducibility.

## Reproduce v3.2

Use Python 3.9 or later, Git and Lean via elan/Lake in this directory. The first command uses the pinned dependencies and requests the compiled cache for the imported modules. Omit the fetch flag once dependencies and modules are available.

~~~sh
python3 verify.py --fetch
python3 check_rejections.py
python3 check_table.py
python3 check_unit_window.py
python3 check_four_changed.py
~~~

- Lean 4.19.0 release 6caaee842e94, mathlib v4.19.0 commit c44e0c8ee63ca166450922a373c7409c5d26b00b. See **lake-manifest.json** for dependency revisions. This run used locally available pinned sources and precompiled dependency modules. The clean-cache run reported by Claude was for v3.
- **verify.py** compares the submitted text with the three statements in **Audit.lean** after restoring the original import, namespace and proof placeholders. It checks the hash of Claude’s submission, compiles all three Lean files with warnings treated as errors and checks 69 distinct declarations for axiom dependencies. The only reported axioms were propext, Classical.choice and Quot.sound. See **lean-audit.txt**.
- The 69 checks comprise 65 declarations in the main development, three restatements of Neon’s submissions and one supplied by Claude. The three restatements apply the main theorems. They check the mathematical contract and do not provide a second derivation. **check_rejections.py** makes temporary altered copies and requires type mismatches if the general ceiling is lowered by one or the excess law is changed. See **rejection-check.txt**.
- **check_four_changed.py** illustrates the extended model with decimal arithmetic at 65-digit precision, computes matched readings by inverse interpolation and checks the opposite sequence at cumulative-length knots. It rewrites **four_changed.csv**. See **four-check.txt**.
- **check_table.py** uses Python's decimal arithmetic and the withdrawal intervals alone. It reads the case, withdrawal and bath compliance to predict a winner, then compares to the archived labels. It does not call the allocator. A tolerance of 1e−14 in the withdrawal fraction handles rounded endpoints. See **table-check.txt**. Its 6,108 matches are a check against simulations of the same equations.
- **check_unit_window.py** compares 7,200 cases against exact piecewise-linear inversion in supply coordinates with H(z) = z and T(z) = 1 − z. It checks the prescribed initial stock directly, then samples all breakpoints of the two inverse curves. Between consecutive breakpoints the difference is affine. The comparison uses exact rational arithmetic. It classified 4,675 starts as infeasible and 2,525 as feasible. Among feasible cases, 338 switched, 325 had only A as a strict leader and 1,862 had only B. It also checked 572 nontrivial pure swaps and the (1, 1, 2) example. See **unit-check.txt**. These finite checks supplement the general Lean proofs.

For the earlier numerical replay, use a copy of **v2_reference/**, which contains its own README. From that copy run the following. The first script needs NumPy. Both scripts regenerate output files.

~~~sh
python3 paired_test.py
python3 stress_test.py
~~~

At the v3 replay, the re-created comparisons.csv, results.json and stress_results.json were byte-identical to the supplied v2 files. This covers 6,108 matched comparisons, 57,344 exact stress pairs and 93 constructed examples. Claude's separate random counts are not included in these totals.

## Mathematical contract

For wall lengths Lᵢ > 0 and minimum densities αᵢ in A and βᵢ in B, assume equal total held amounts, ΣLᵢαᵢ = ΣLᵢβᵢ. The lengths and minimum densities stay fixed during each sweep. Write

    F(z) = H(z) + Σ Lᵢ max(z, αᵢ)
    G(z) = H(z) + Σ Lᵢ max(z, βᵢ)
    D(z) = F(z) − G(z).

The unchanged background inventory H must increase strictly on the accessible set. A common observed tension T must decrease strictly there. At a matched supply F(z_A) = G(z_B), the sign of T(z_A) − T(z_B) equals the sign of D(z_B). A decreasing supply sweep reverses the order of samples. The upper bounds need neither differentiability nor continuity. To guarantee matched examples, we assume H continuous on the unit interval as well.

Take any ordered sequence of m strict alternating leads. Ties are skipped. For m positive, R = m − 1. When there is no strict lead, m = 0 and we assign zero reversals. Lean uses truncated subtraction on natural numbers, so 0 − 1 = 0. An empty list of observations by itself cannot imply that two curves coincide. Define N by pooling the distinct cumulative activated lengths strictly between zero and total length from the two preparations. Tied minima activate together. Lean proves m ≤ N, which includes the all-ties case. No universal sharpness claim for every fixed geometry or every N is made.

| Scope for k ≥ 2 | Maximum R or upper bound | Reverse implication |
|---|---|---|
| Free choice of positive lengths | 2k − 3, sharp | k ≥ ceil((R + 3)/2) |
| Equal lengths | k − 2, sharp | k ≥ R + 2 |
| Same activation order, including ties | at most k − 2 | k ≥ R + 2 |

The bounds constrain the number of participating changed walls under the model. They do not identify individual walls. Establish that number independently before using a reversal to reject a particular setup. Zero reversals alone cannot establish that any walls changed.

## The two-wall experiment

Let x and y be positive lengths. Use fixed amounts A = (u + d, v) and B = (u, v + d), with 0 < u < v and d > 0. Between experiments the geometry may change. Within one experiment the lengths and amounts remain fixed across the supply sweep. Minimum densities are α = ((u + d)/x, v/y) and β = (u/x, (v + d)/y).

### The starting condition

The protocol sets normalized free density to 1 with target supply H(1) + x + y. That is the same target for A and B at any one geometry. It can change between geometries. Each inventory includes the two terms max(length × density, held amount). No wall can compensate for another wall exceeding its assigned amount at density 1.

    F(1) = G(1) = H(1) + x + y    iff    x ≥ u + d and y ≥ v + d.

These conditions are equivalent to all four individual minima being at most one. Positivity gives their lower bounds. Merely requiring F(1) = G(1) without a prescribed target is weaker. At density zero F(0) = G(0) = H(0) + u + v + d. A continuous strictly increasing background ensures a matching density in A for every interior density in B.

The ceiling here is a consequence of the selected initial condition. We have no experimental measurement of a material's maximum packing density. A different starting supply or an intervention holding minimum densities fixed would define another experiment.

### The switching condition

Write C(t) = min(d, max(t, 0)). The common background cancels and D(z) = C(yz − v) − C(xz − u). The unrestricted algebra gives the following cases.

- If x/y ≤ u/v, D is everywhere nonnegative and A never pulls less.
- If x/y ≥ (u + d)/(v + d), D is everywhere nonpositive and B never pulls less.
- If u/v < x/y < (u + d)/(v + d), let z* = (v − u)/(y − x). B leads on u/x < z < z*. A leads on z* < z < (u + d)/x. All other points are ties. Use z = z_B for matched pulls. Increasing withdrawal reverses the order of leaders.

**Combine both tests.** For this unit-start protocol, a full continuous supply sweep supports both leaders exactly when the two capacity inequalities and the two strict ratio inequalities hold. In that interval,

    0 < u/x < v/y < z* < (v + d)/y < (u + d)/x ≤ 1.

This gives two explicit interior witnesses in B at v/y and (v + d)/y, even when (u + d)/x = 1. Lean proves the corresponding A densities exist and the two supplies are ordered. A valid but truncated experiment may miss a sign, and a finite sensor may miss a small difference. An infeasible start is a separate failure. The common sign criterion gives no permission to classify that invalid setup as a physical reversal or as a null result.

### The corrected December intervals

The original geometry has a = 4 − 4/√3, b = 4/√3, r = a/b = √3 − 1. Let ρ be the initial free density. Use b as length unit, ρ as density unit and ρb as held-amount unit. Then u = r/10, v = (5 − 4r)/10 and d = 8r/10. The unrestricted ratio thresholds are r/(5 − 4r) and 9r/(5 + 4r). The initial capacities require x ≥ 9r/10 and y ≥ (5 + 4r)/10.

| Variation | Exact feasible interval giving one switch | Endpoints rounded for orientation |
|---|---|---|
| Keep y = 1, vary x | u + d ≤ x < (u + d)/(v + d) | [0.65884573, 0.83101518) |
| Keep x = 1, vary y | (v + d)/(u + d) < y < v/u | (1.20334745, 2.83012702) |

Use the exact expressions at boundaries. For y = 1 the lower capacity endpoint is included. Below it, F(1) > G(1) and the prescribed common start is impossible. For x = 1, the lower ratio boundary is reachable at y = v/u, where A never pulls less. In particular the same ratio 1/2 gives an impossible start for (x, y) = (1/2, 1) and a valid switch for (1, 2). These comparisons concern the abstract fixed-amount allocator, with no claim of mechanical feasibility for a particular material.

### Archived simulation settings

Here V denotes bath compliance, distinct from the base amount v. In the original mixed case x = r, y = 1. With w = V/b, let S = r + 4 + w. The three other long walls and the bath give H(z) = (3 + w)z after subtraction of the common bath offset and normalization. The supply is (1 − f)S. At z* = 1/2, it is S/2 + 0.4r. Hence f* = 1/2 − 0.4r/S. At V = 2, the certified interval is 0.44769268 < f* < 0.44769269. In the equal case x = y = 1, the original short wall returns to the background.


The pure-swap control holds the same two minima in reverse order on equal walls. The two inventories agree pointwise, hence a matched supply yields the same density and the same pull for any common readout T. In the archived units the two minima are √3/4 ± 2r/5, both strictly inside the unit interval. This proof does not assume u < v.

## A fixed geometry can have a smaller maximum

The general construction uses one wall of length 1 and k − 1 walls of length 2. At k = 3 this gives (1, 2, 2) and three reversals. In contrast, (1, 1, 2) has only the possible proper sums 1, 2 and 3, giving at most three alternating leads and two reversals. The exact example below reaches that limit.

    L = (1, 1, 2)
    α = (2, 2, 6) / 8
    β = (1, 7, 4) / 8
    Σ Lᵢαᵢ = Σ Lᵢβᵢ = 2
    z_B = (2, 4, 6) / 8
    D(z_B) = (−1, 1, −1) / 8

The alternating leaders are B, A, B. All three walls change. The existence proof for matched observations uses continuity of H. The upper bound on existing observations does not require continuity.


## Complete withdrawal intervals

Normalize free density z by its initial value ρ. The passive tension is T(z) = 1 + 4/9 − (ρz)²/2, with ρ > 0. Strict decrease holds for 0 ≤ z ≤ 1. Claude’s original theorem requires a globally strictly decreasing function and retains two tests in density coordinates. The new proof uses the physical interval and eliminates those tests. A statement about the quadratic on all real numbers would be false.

Assume both measurements satisfy their normalized stock equations at the same supply (1 − f)S with z_A and z_B in [0, 1]. Take S = r + 4 + w, w = V/b ≥ 0. Define

    f* = 1/2 − 2r/(5S)
    f_m = 1 − [u + v + d + (3 + w)/10] / S
    f_e = 1 − (v + d)
    f_l = 1 − [u + v + d + (r + 2 + w)u] / S.

| Case | A strictly leads | B strictly leads |
|---|---|---|
| Original mixed lengths | 1/10 < f < f* | f* < f < f_m |
| Equal lengths, same amounts | Never | f_e < f < f_l |
| Equal lengths, pure swap | Never | Never |

All other matched readings are ties. At V = 2, the exact bounds in **TwoWall.all_endpoints** place f*, f_m, f_e and f_l in the respective open intervals (0.44769268, 0.44769269), (0.77623956, 0.77623957), (0.20717967, 0.20717968) and (0.79824803, 0.79824804). These are certificates in real arithmetic. A measured sensor response and the floating-point outputs are outside the formal proof.

## The five-site limit and a sharp family

Put the changed sites first and group the unchanged sites into a second block. **absorb_unchanged** and **binding_reduction** transfer the common block into the background and cancel its contribution to total binding. Positive lengths make the new background strictly increasing if the old one is. The proof assumes that the two blocks have been identified and ordered. It does not infer site identities.

A five-site geometry that retains at least one unchanged site permits at most four changed sites. **passive_five_bound** gives at most five reversals. With a long passive probe only three long sites remain available. The archived **material_v3_1.py** takes two binding inputs followed by three zeros. In that specific implementation the mixed ceiling is one and the equal-length ceiling is zero.

For the mathematical extension let one site have normalized length 0 < r < 1 and let n ≥ 1 others have length 1. Use the following minima divided by 2n + 2.

| Wall | A numerator | B numerator |
|---|---|---|
| Short | 2n + 1 | 1 |
| Long i, 0 ≤ i < n | 2i + 2 − r | 2i + 2 + r |

The weighted totals agree. Before division the excess gap at the 2n successive long-wall minima alternates between −r(1 − r) and +r(1 − r). Scaling into (0, 1) divides these values by 2n + 2. Therefore 2n − 1 = 2k − 3 reversals are attainable, for k = n + 1. This sharpness statement covers the specified length family and allows varying the minima. It does not apply to all fixed geometries or prescribe what happens for arbitrary fixed amounts.

For n = 3 and r = √3 − 1, the formal construction yields six strict matched leads. The table in the PDF illustrates them for H(z) = (1 + w)z, V = 2 and ρ = 0.6. Its percentages identify sample supplies. They are distinct from switch thresholds. No changes were made to the archived two-input simulator.

## Counting on the second axis

For p from zero to total length, order walls by minimum density and take the lowest p units of length. With a threshold t at the cutoff, take all lengths below t and charge the remaining length at t. No tie-breaking convention is needed. Let E be the excess and C the resulting cost.

    C(p) = max_z [p z − E(z)]
         = Σ_{αᵢ < t} Lᵢαᵢ + (p − Σ_{αᵢ < t} Lᵢ)t.

Lean defines C as a supremum. **Dual.pivot** and **Dual.prefix_formula** prove attainment and the finite expression. **Dual.finite_crossing_equivalence** proves that for every m and starting orientation, a strictly alternating sequence of m samples on one axis exists exactly when the opposite sequence exists on the other. This proves equality of strict reversal counts even at coincident thresholds. It does not pair individual zero locations. The argument uses a supporting line to produce a dual witness and strict ordering to preserve the sequence. No derivatives are required.

This finite result concerns excess on the unit density interval and cumulative cost on the full length interval. It needs positive lengths, at least one wall and unit-interval minima. Equality of total binding is needed separately to compare the excess difference with the matched pull difference. A limited experimental sweep may miss signs.

## Guide to the Lean file

| Part | Declaration or group |
|---|---|
| Lead count and bounds | alternating_leads_le_properSlopes, general_reversal_bound, equal_length_reversal_bound |
| Matching order and minimum count | same_order_bound, minimum_walls |
| Matched observations | matched_sign, matched_reversal_bounds |
| Constructive sharpness for all k ≥ 2 | equal_length_sharp, general_sharp, matched_sharp |
| TwoWall | readout_iff, A_never_weaker_iff, B_never_weaker_iff, strict_window, crossing_order, sign_intervals |
| TwoWall, normalized example | control_window, control_certificates, equal_control, mixed_control, mixed_withdrawal, withdrawal_certificate |
| TwoWall, initialization | fits_iff, common_start_iff, invalid_short_start, common_end |
| TwoWall, restricted range and pulls | unit_window, interior_match, matched_unit_window |
| TwoWall, pure swap | delta_swap, swap_inventory, swap_tie |
| TwoWall, December geometry | control_caps, control_y_one, control_x_one, archived_setups, same_ratio |
| Fixed112 | possible, at_most_two, two_attained, matched_at_most_two, matched_two |
| TwoWall, actual readout | probe_decreases, mixed_probe, equal_probe, all_endpoints |
| Changed-site accounting | absorb_unchanged, binding_reduction, passive_five_bound |
| Dual | pattern_iff, pivot, prefix_formula, discrete_pair, finite_crossing_equivalence |
| OneShort | balanced, gap, sharp, matched_sharp_for_ratio, five_site_example |
| Supplied check in ClaudeChecks.lean | TwoWall.mixed_headline |

## Prior work and credit

Length weights pᵢ = Lᵢ/ΣLᵢ turn each preparation into a distribution of minimum **densities**. For nonnegative minima, the excess divided by total length is the integrated distribution function E[(z − X)₊]. In the convention of Gushchin and Borzykh the stop-loss transform is E[(X − z)₊]. Their difference is z − E[X], so comparing A and B at equal means gives the same difference either way. Equal total binding gives equal means. Over the full range, D ≥ 0 everywhere means A is at least as spread out as B in convex order. Ties are allowed. For equal weights this is majorization. With unequal lengths it is important to use the weighted minima. This interpretation is background, not a separate formalization of convex order.


- Ian Jewitt, [Notes on the ‘Shape’ of Distributions](https://www.rasmusen.org/special/jewitt%20NotesonShapeofDistributions.pdf#page=8), unpublished notes, June 2004. Section 2.3.1, Lemma 1, p. 8 states the crossing relation. The [appendix, pp. 20–21](https://www.rasmusen.org/special/jewitt%20NotesonShapeofDistributions.pdf#page=20) assumes differentiability of the difference for simplicity. The Lean proof above establishes a finite version directly, including corners.
- Gushchin and Borzykh, [Integrated quantile functions: properties and applications](https://doi.org/10.15559/17-VMSTA88), 2017. Equations (1) and (2) distinguish the transforms. Theorem 3 gives conjugacy and Theorem 5 characterizes convex order. We do not cite these theorems as proof of the crossing count or the finite ceilings.

The references were present before Claude’s v3 audit. The two sources and a targeted search do not establish priority for the precise finite ceilings or constructions. The publication history remains open.

Michael S. Moniz developed Tube Universe. Neon (Gemini) supplied the Lean blueprint and flagged the unit ceiling and the (1, 1, 2) example. Claude (Anthropic) contributed the allocator, equal-length insight, length scan, convex-order interpretation, v3 replication and mixed_headline. ChatGPT (OpenAI) developed the proofs, checks and note.
