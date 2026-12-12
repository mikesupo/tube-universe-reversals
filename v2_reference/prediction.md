# Five walls and two allocations

**Pre-computation specification • 11 December 2026 • Michael S. Moniz, Tube Universe concept • ChatGPT, proposed intervention and derivation**

Written after inspecting the existing equations and before evaluating these preparations in the archived code. This is an internal prediction record. It has no independent timestamp or external registration. Its target is the fixed-geometry material component. All quantities use the archived dimensionless units.

## Intervention

Hold the two junctions at X0 and all outside anchors fixed. The central wall has length a = 4 − 4/√3 and the lower-left wall has length b = 4/√3. The three passive walls each have length b. Read the upper-right wall, index 4, as primary, also checking the other two passive walls. Use the nominal case with both preferred-length coefficients 1, k = 4, H = 4, V′ = β = 1, formation cost e = 0.1, and the archived reference lengths. Primary density ρ = 0.6 and bath compliance v = 2. Repeat for (ρ, v) = (0.2, 2), (0.6, 20), and (0.2, 20).

The following binding fractions are imposed and maintained by the experimenter, with independent reactions taken by the clamps. The archive allows b_i = 2ρ L_i x_i. Use two preparations with exactly the same total amount bound.

- A, enriched on the shorter wall. Set x_0 = 0.45 and x_1 = 0.25 − 0.20 a/b.
- B, enriched on the longer wall. Set x_0 = 0.05 and x_1 = 0.25 + 0.20 a/b.

Let S = a + 4b + v. The original material amount is M0 = ve + ρS. At each withdrawal fraction f, reduce the accessible inventory to M = ve + (1 − f)ρS. Count the removed amount separately. Allow material to equilibrate while all geometry, bound amounts, and capacities stay fixed. Use independent equilibria. No assertion about stability after clamp release or the cost of preparation.

## Predictions

Let Δ mean upper-right tension in A minus tension in B. Set P = S − a, Q = S − b, f* = 1/2 − 0.4a/S, and d = PQ / [2S(P + Q)]. The two primary probes are f− = f* − d and f+ = f* + d. They were chosen algebraically for a clean contrast. Also check withdrawals of 25% and 60% independently of this choice.

1. Δ = 0 initially and at f = 0.05. It becomes positive above 0.10, crosses zero at f*, becomes negative, and returns to zero at f = 0.90 − 1.6/S. The late control is f = 0.95 − 1.8/S. Score the full interval from zero to the late control.
2. At f− and f+, Δ is respectively +3C and −C, with C = ρ²(b − a) / [8(P + Q)]. The 25% and 60% contrasts must be positive and negative, respectively. The predicted amplitude scales as ρ² at fixed v. The other passive walls must give the same differences.
3. A memoryless local elastic network under fixed geometry, or any response depending only on geometry and aggregate material totals, gives Δ = 0 throughout. A stricter comparison keeps the same allocation and distinct local floors but takes tension affine in passive density, with arbitrary offset and a common slope. It gives a ratio of magnitudes 1 and opposite signs for a nonzero slope. A conventional model using the same floors, free allocation and quadratic density pressure is an exact rival. None of these observations can select the cosmological interpretation over that rival.

## Checks and rejection

Use the archived allocation and tension code. Compare the result with a separate scalar mass-balance solution by bisection and with an independent force computed by differentiating the minimized energy. Use 501 evenly spaced points from 0 to the late control plus all named probes and boundaries. For numerical consistency require absolute error below 1e−10 in tension contrasts, analytical probe predictions, inventory balance and nulls. Require the stated signs away from boundary roundoff, and error below 1e−7 with a centered energy derivative at both primary probes, varying only the passive edge length via its outside anchor. Report any violations without selecting other doses or preparations.

For a future physical test calibrate geometry, pressure law coefficients, accessible inventory, bound amounts and force scale independently. Establish equilibrium and clamp isolation. Carry all uncertainties into simultaneous bounds on the contrasts and predictions. Reject this realization if a valid measurement excludes a required prediction, including a precise null at either primary dose, reversed ordering, a resolved nonzero crossing contrast at f*, or a resolved departure of Δ(f−) + 3Δ(f+) from zero. Require both predicted signs and exclusion of the equal-magnitude rival before claiming discrimination. Unresolved agreement, broken clamps, or unconstrained calibration cannot discriminate the laws. Confirmation of a model identity by its own code counts only as a consistency check.
