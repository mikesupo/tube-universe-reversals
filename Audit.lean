/- Statement compatibility check of the three submitted statements. The definitions,
hypotheses and conclusions are those of the provided Gemini file. The
namespace and import have changed, and theorem applications supply the proofs. -/
import TubeUniverseReversals

open Finset

namespace NeonContract

variable {k : ℕ}

/-- Excess inventory above the bound floor: ∑ L_i * max(z - α_i, 0).
    Under equal total binding (∑ L_i α_i = ∑ L_i β_i), this differs from
    F(z) - H(z) by the same constant for both A and B, so D(z) = excess L α z - excess L β z. -/
noncomputable def excess (L α : Fin k → ℝ) (z : ℝ) : ℝ :=
  ∑ i : Fin k, L i * max (z - α i) 0

/-- Left-open active slope of `excess L α` at density `z`. -/
noncomputable def activeSlope (L α : Fin k → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => α i < z), L i

/-- Nonempty proper prefix sums of `L` ordered by `α` (no sorting boilerplate needed). -/
noncomputable def properSlopes (L α : Fin k → ℝ) : Finset ℝ :=
  (univ.image (fun i => ∑ j ∈ univ.filter (fun j => α j ≤ α i), L j)) \ {0, ∑ j : Fin k, L j}

/-- `z` witnesses `m` alternating strict leads (i.e., `m - 1` sign reversals). -/
def AlternatingLeads (L α β : Fin k → ℝ) {m : ℕ} (z : Fin m → ℝ) : Prop :=
  StrictMono z ∧
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ j : Fin m, 0 < s * (-1 : ℝ) ^ (j : ℕ) * (excess L α (z j) - excess L β (z j))

/-- Master theorem: at most `N` alternating leads (`R ≤ N - 1`), where `N` is the
    number of distinct nonempty proper prefix sums across both preparations. -/
theorem alternating_leads_le_properSlopes
    (L α β : Fin k → ℝ)
    (hL : ∀ i, 0 < L i)
    (h_eq : ∑ i, L i * α i = ∑ i, L i * β i)
    {m : ℕ} (z : Fin m → ℝ)
    (h_alt : AlternatingLeads L α β z) :
    m ≤ (properSlopes L α ∪ properSlopes L β).card := by
  exact TubeUniverse.alternating_leads_le_properSlopes L α β hL h_eq z h_alt

/-- Corollary 1 (General positive lengths): `m ≤ 2k - 2`, i.e., `R ≤ 2k - 3`. -/
theorem general_reversal_bound
    (L α β : Fin k → ℝ) (hk : 2 ≤ k)
    (hL : ∀ i, 0 < L i)
    (h_eq : ∑ i, L i * α i = ∑ i, L i * β i)
    {m : ℕ} (z : Fin m → ℝ)
    (h_alt : AlternatingLeads L α β z) :
    m - 1 ≤ 2 * k - 3 := by
  exact TubeUniverse.general_reversal_bound L α β hk hL h_eq z h_alt

/-- Corollary 2 (Equal lengths): `m ≤ k - 1`, i.e., `R ≤ k - 2`. -/
theorem equal_length_reversal_bound
    (c : ℝ) (hc : 0 < c) (α β : Fin k → ℝ) (hk : 2 ≤ k)
    (h_eq : ∑ i, c * α i = ∑ i, c * β i)
    {m : ℕ} (z : Fin m → ℝ)
    (h_alt : AlternatingLeads (fun _ => c) α β z) :
    m - 1 ≤ k - 2 := by
  exact TubeUniverse.equal_length_reversal_bound c hc α β hk h_eq z h_alt

end NeonContract

#print axioms NeonContract.alternating_leads_le_properSlopes
#print axioms NeonContract.general_reversal_bound
#print axioms NeonContract.equal_length_reversal_bound
#print axioms TubeUniverse.alternating_leads_le_properSlopes
#print axioms TubeUniverse.general_reversal_bound
#print axioms TubeUniverse.equal_length_reversal_bound
#print axioms TubeUniverse.same_order_bound
#print axioms TubeUniverse.minimum_walls
#print axioms TubeUniverse.matched_sign
#print axioms TubeUniverse.matched_reversal_bounds
#print axioms TubeUniverse.equal_length_sharp
#print axioms TubeUniverse.general_sharp
#print axioms TubeUniverse.matched_sharp
#print axioms TubeUniverse.TwoWall.delta_eq_excess
#print axioms TubeUniverse.TwoWall.readout_iff
#print axioms TubeUniverse.TwoWall.B_never_weaker_iff
#print axioms TubeUniverse.TwoWall.A_never_weaker_iff
#print axioms TubeUniverse.TwoWall.strict_window
#print axioms TubeUniverse.TwoWall.crossing_order
#print axioms TubeUniverse.TwoWall.sign_intervals
#print axioms TubeUniverse.TwoWall.control_window
#print axioms TubeUniverse.TwoWall.control_certificates
#print axioms TubeUniverse.TwoWall.equal_control
#print axioms TubeUniverse.TwoWall.mixed_control
#print axioms TubeUniverse.TwoWall.mixed_withdrawal
#print axioms TubeUniverse.TwoWall.withdrawal_certificate
#print axioms TubeUniverse.TwoWall.fits_iff
#print axioms TubeUniverse.TwoWall.common_start_iff
#print axioms TubeUniverse.TwoWall.common_end
#print axioms TubeUniverse.TwoWall.invalid_short_start
#print axioms TubeUniverse.TwoWall.unit_window
#print axioms TubeUniverse.TwoWall.swap_inventory
#print axioms TubeUniverse.TwoWall.swap_tie
#print axioms TubeUniverse.TwoWall.delta_swap
#print axioms TubeUniverse.TwoWall.interior_match
#print axioms TubeUniverse.TwoWall.matched_unit_window
#print axioms TubeUniverse.TwoWall.control_caps
#print axioms TubeUniverse.TwoWall.control_y_one
#print axioms TubeUniverse.TwoWall.control_x_one
#print axioms TubeUniverse.TwoWall.archived_setups
#print axioms TubeUniverse.TwoWall.same_ratio
#print axioms TubeUniverse.Fixed112.possible
#print axioms TubeUniverse.Fixed112.at_most_two
#print axioms TubeUniverse.Fixed112.two_attained
#print axioms TubeUniverse.Fixed112.matched_at_most_two
#print axioms TubeUniverse.Fixed112.matched_two
#print axioms TubeUniverse.TwoWall.probe_decreases
#print axioms TubeUniverse.TwoWall.mixed_intervals
#print axioms TubeUniverse.TwoWall.mixed_probe
#print axioms TubeUniverse.TwoWall.equal_lead_iff
#print axioms TubeUniverse.TwoWall.equal_intervals
#print axioms TubeUniverse.TwoWall.equal_probe
#print axioms TubeUniverse.TwoWall.all_endpoints
#print axioms TubeUniverse.absorb_unchanged
#print axioms TubeUniverse.binding_reduction
#print axioms TubeUniverse.passive_five_bound
#print axioms TubeUniverse.Dual.Pair.flip
#print axioms TubeUniverse.Dual.transfer
#print axioms TubeUniverse.Dual.pattern_iff
#print axioms TubeUniverse.Dual.pivot
#print axioms TubeUniverse.Dual.prefix_formula
#print axioms TubeUniverse.Dual.discrete_pair
#print axioms TubeUniverse.Dual.finite_crossing_equivalence
#print axioms TubeUniverse.OneShort.balanced
#print axioms TubeUniverse.OneShort.gap
#print axioms TubeUniverse.OneShort.sharp
#print axioms TubeUniverse.OneShort.matched_sharp_for_ratio
#print axioms TubeUniverse.OneShort.five_site_example
