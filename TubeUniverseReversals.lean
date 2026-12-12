/-
Tube Universe  |  Reversals in a shared reservoir  |  v3.2, December 2026
Michael S. Moniz developed Tube Universe. Neon (Gemini) supplied the Lean blueprint and flagged the unit ceiling and the (1, 1, 2) example. Claude (Anthropic) contributed the allocator, equal-length insight, length scan, convex-order interpretation, v3 replication and mixed_headline. ChatGPT (OpenAI) developed the proofs, checks and note.
Lean 4.19.0 with mathlib v4.19.0. For stated hypotheses and scope see README.md.
Jewitt (2004) is a prior crossing-count reference. The discrete proof here
does not invoke his lemma. We make no mathematical priority claim.
-/

import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Real.Sqrt

/-! ## 1. Alternating leads and the two upper bounds -/

open Finset

namespace TubeUniverse

variable {k : ℕ}

/-- The part of the allocation above the sum of the binding minima. -/
noncomputable def excess (L α : Fin k → ℝ) (z : ℝ) : ℝ :=
  ∑ i : Fin k, L i * max (z - α i) 0

/-- Slope of the supporting line from the left. -/
noncomputable def activeSlope (L α : Fin k → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => α i < z), L i

/-- All attainable interior slopes. Equal thresholds enter together. -/
noncomputable def properSlopes (L α : Fin k → ℝ) : Finset ℝ :=
  (univ.image (fun i => ∑ j ∈ univ.filter (fun j => α j ≤ α i), L j)) \ {0, ∑ j : Fin k, L j}

/-- m samples with opposite strict leads at each successive pair. -/
def AlternatingLeads (L α β : Fin k → ℝ) {m : ℕ} (z : Fin m → ℝ) : Prop :=
  StrictMono z ∧
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ j : Fin m, 0 < s * (-1 : ℝ) ^ (j : ℕ) * (excess L α (z j) - excess L β (z j))

/-- A sum of supporting lines supports the total excess. -/
theorem supporting_line {L : Fin k → ℝ} (hL : ∀ i, 0 < L i)
    (α : Fin k → ℝ) (z x : ℝ) :
    excess L α z + activeSlope L α z * (x - z) ≤ excess L α x := by
  unfold excess activeSlope
  rw [sum_mul, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : α i < z
  · rw [if_pos h, max_eq_left (sub_nonneg.mpr h.le), ← mul_add, sub_add_sub_cancel']
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hL i).le
  · rw [if_neg h, max_eq_right (sub_nonpos.mpr (not_lt.mp h)), mul_zero, add_zero]
    exact mul_nonneg (hL i).le (le_max_right _ _)

/-- A strict lead cannot be witnessed by either common end line. -/
theorem lead_proper {L α β : Fin k → ℝ} {z : ℝ} (hL : ∀ i, 0 < L i)
    (heq : ∑ i, L i * α i = ∑ i, L i * β i) (h : excess L β z < excess L α z) :
    activeSlope L α z ∈ properSlopes L α := by
  have h0 : 0 ≤ excess L β z :=
    sum_nonneg fun i _ => mul_nonneg (hL i).le (le_max_right _ _)
  let S := univ.filter fun i => α i < z
  have hne : S.Nonempty := by
    by_contra hn
    have hall : ∀ i, z ≤ α i := fun i =>
      le_of_not_gt fun hi => hn ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    have hz : excess L α z = 0 := sum_eq_zero fun i _ => by
      rw [max_eq_right (sub_nonpos.mpr (hall i)), mul_zero]
    exact (h0.trans_lt h).ne hz.symm
  have missing : ∃ i, ¬ α i < z := by
    by_contra! hall
    have hb : ∑ i, L i * (z - β i) ≤ excess L β z :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hL i).le
    apply (not_le_of_gt h)
    refine le_trans (le_of_eq ?_) hb
    unfold excess
    simp only [max_eq_left (sub_nonneg.mpr (hall _).le), mul_sub, sum_sub_distrib, heq]
  have hlt : activeSlope L α z < ∑ i, L i := by
    rw [activeSlope, sum_filter]
    obtain ⟨i, hi⟩ := missing
    refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
    · split
      · exact le_rfl
      · exact (hL j).le
    · rw [if_neg hi]
      exact hL i
  have hp : 0 < activeSlope L α z := sum_pos (fun i _ => hL i) hne
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image α hne
  have hS : univ.filter (fun j => α j ≤ α i) = S := by
    ext j
    exact ⟨fun hj => mem_filter.mpr ⟨mem_univ j,
      lt_of_le_of_lt (mem_filter.mp hj).2 (mem_filter.mp hi).2⟩,
      fun hj => mem_filter.mpr ⟨mem_univ j, hmax j hj⟩⟩
  refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i, mem_univ _, ?_⟩, ?_⟩
  · rw [hS]
    rfl
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨hp.ne', hlt.ne⟩

/-- When the lead changes, the two touching lines have strictly ordered slopes. -/
theorem switch_slope_lt {L α β : Fin k → ℝ} {x y : ℝ}
    (hL : ∀ i, 0 < L i) (hxy : x < y)
    (hx : excess L β x < excess L α x) (hy : excess L α y < excess L β y) :
    activeSlope L α x < activeSlope L β y := by
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hxy.le)
  linarith only [supporting_line hL α x y, supporting_line hL β y x, hx, hy]

/-- Every strict alternation uses a new attainable interior slope. -/
theorem alternating_leads_le_properSlopes
    (L α β : Fin k → ℝ)
    (hL : ∀ i, 0 < L i)
    (h_eq : ∑ i, L i * α i = ∑ i, L i * β i)
    {m : ℕ} (z : Fin m → ℝ)
    (h_alt : AlternatingLeads L α β z) :
    m ≤ (properSlopes L α ∪ properSlopes L β).card := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨hz, s, _, hs⟩ := h_alt
    let slope (i : Fin (n+1)) := if excess L β (z i) < excess L α (z i)
      then activeSlope L α (z i) else activeSlope L β (z i)
    have mem (i : Fin (n+1)) : slope i ∈ properSlopes L α ∪ properSlopes L β := by
      rcases mul_pos_iff.mp (hs i) with ⟨_, ha⟩ | ⟨_, hb⟩
      · have h := sub_pos.mp ha
        simp only [slope, if_pos h]
        exact mem_union_left _ (lead_proper hL h_eq h)
      · have h := sub_neg.mp hb
        simp only [slope, if_neg h.asymm]
        exact mem_union_right _ (lead_proper hL h_eq.symm h)
    have mono : StrictMono slope := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hxy := hz (Fin.castSucc_lt_succ i)
      have f := hs i.castSucc
      have g := hs i.succ
      rw [Fin.coe_castSucc] at f
      rw [Fin.val_succ, pow_succ, ← mul_assoc, mul_neg_one, neg_mul, neg_pos] at g
      rcases mul_pos_iff.mp f with ⟨hpos, ha⟩ | ⟨hneg, hb⟩ <;>
        rcases mul_neg_iff.mp g with ⟨hpos', hc⟩ | ⟨hneg', hd⟩
      · have h1 := sub_pos.mp ha
        have h2 := sub_neg.mp hc
        simp only [slope, if_pos h1, if_neg h2.asymm]
        exact switch_slope_lt hL hxy h1 h2
      · exact (hpos.asymm hneg').elim
      · exact (hneg.asymm hpos').elim
      · have h1 := sub_neg.mp hb
        have h2 := sub_pos.mp hd
        simp only [slope, if_neg h1.asymm, if_pos h2]
        exact switch_slope_lt hL hxy h1 h2
    simpa using card_le_card_of_injOn (s := univ) slope (fun i _ => mem i) mono.injective.injOn

/-- A largest minimum gives the full slope, which does not belong to the interior. -/
theorem properSlopes_card_le (L α : Fin k → ℝ) (hk : 0 < k) :
    (properSlopes L α).card ≤ k - 1 := by
  let f (i : Fin k) := ∑ j ∈ univ.filter (fun j => α j ≤ α i), L j
  obtain ⟨i, hi, h⟩ := univ.exists_max_image α ⟨⟨0,hk⟩, mem_univ _⟩
  have htop : f i = ∑ j, L j := by
    unfold f
    rw [filter_eq_self.mpr h]
  have hss : properSlopes L α ⊂ univ.image f := by
    refine (ssubset_iff_of_subset sdiff_subset).mpr ⟨f i, mem_image_of_mem _ hi, ?_⟩
    rw [htop]
    simp [properSlopes]
  have bound := (card_lt_card hss).trans_le card_image_le
  rw [card_univ, Fintype.card_fin] at bound
  omega

/-- General reversal bound. -/
theorem general_reversal_bound
    (L α β : Fin k → ℝ) (hk : 2 ≤ k)
    (hL : ∀ i, 0 < L i)
    (h_eq : ∑ i, L i * α i = ∑ i, L i * β i)
    {m : ℕ} (z : Fin m → ℝ)
    (h_alt : AlternatingLeads L α β z) :
    m - 1 ≤ 2 * k - 3 := by
  have h := (alternating_leads_le_properSlopes L α β hL h_eq z h_alt).trans
    ((card_union_le _ _).trans (Nat.add_le_add (properSlopes_card_le L α (by omega))
      (properSlopes_card_le L β (by omega))))
  omega

/-- The same discrete set contains the interior slopes of every equal-length preparation. -/
theorem equal_slopes_subset (c : ℝ) (α : Fin k → ℝ) :
    properSlopes (fun _ => c) α ⊆ (Ico 1 k).image (fun n : ℕ => (n : ℝ) * c) := by
  intro t ht
  obtain ⟨himg, hout⟩ := mem_sdiff.mp ht
  obtain ⟨i, _, rfl⟩ := mem_image.mp himg
  let S := univ.filter (fun j => α j ≤ α i)
  have hne : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, le_rfl⟩⟩
  have hproper : S ≠ univ := by
    intro he
    apply hout
    exact mem_insert_of_mem (mem_singleton.mpr (congrArg (fun s : Finset (Fin k) => ∑ _j ∈ s, c) he))
  have hlt := (card_lt_iff_ne_univ S).mpr hproper
  rw [Fintype.card_fin] at hlt
  exact mem_image.mpr ⟨S.card, mem_Ico.mpr ⟨card_pos.mpr hne, hlt⟩,
    (sum_const c).trans (nsmul_eq_mul _ _) |>.symm⟩

/-- Equal-length reversal bound. -/
theorem equal_length_reversal_bound
    (c : ℝ) (hc : 0 < c) (α β : Fin k → ℝ) (hk : 2 ≤ k)
    (h_eq : ∑ i, c * α i = ∑ i, c * β i)
    {m : ℕ} (z : Fin m → ℝ)
    (h_alt : AlternatingLeads (fun _ => c) α β z) :
    m - 1 ≤ k - 2 := by
  have h := alternating_leads_le_properSlopes (fun _ => c) α β (fun _ => hc) h_eq z h_alt
  have h' := h.trans ((card_le_card (union_subset (equal_slopes_subset c α)
    (equal_slopes_subset c β))).trans card_image_le)
  rw [Nat.card_Ico] at h'
  omega

end TubeUniverse

/-! ## 2. Matching activation orders and inverse bounds -/

namespace TubeUniverse

variable {k m : ℕ}

/-- The k−2 bound also holds when the two activation orders agree,
including all ties. No equality between wall lengths is needed. -/
theorem same_order_bound {L α β : Fin k → ℝ} (hk : 2 ≤ k)
    (hL : ∀ i, 0 < L i) (he : ∑ i, L i * α i = ∑ i, L i * β i)
    (hord : ∀ i j, α i ≤ α j ↔ β i ≤ β j)
    {z : Fin m → ℝ} (hz : AlternatingLeads L α β z) :
    m-1 ≤ k-2 := by
  have e (i : Fin k) : univ.filter (fun j => α j ≤ α i) =
      univ.filter (fun j => β j ≤ β i) := by
    ext j
    simp only [mem_filter, hord j i]
  have eq : properSlopes L α = properSlopes L β := by
    simp only [properSlopes, e]
  have h := alternating_leads_le_properSlopes L α β hL he z hz
  rw [eq, union_idempotent] at h
  have := properSlopes_card_le L β (by omega)
  omega

/-- Read the bounds backwards. R = m−1 for a sequence of m strict
alternating observations. Natural division implements the ceiling here. -/
theorem minimum_walls {L α β : Fin k → ℝ} (hk : 2 ≤ k)
    (hL : ∀ i, 0 < L i) (he : ∑ i, L i * α i = ∑ i, L i * β i)
    {z : Fin m → ℝ} (hz : AlternatingLeads L α β z) :
    ((m-1)+4)/2 ≤ k ∧ ((∃ c, ∀ i, L i = c) → (m-1)+2 ≤ k) := by
  constructor
  · have := general_reversal_bound L α β hk hL he z hz
    omega
  · rintro ⟨c,hc⟩
    have e : L = fun _ => c := funext hc
    subst L
    have := equal_length_reversal_bound c (hL ⟨0, by omega⟩) α β hk he z hz
    omega

end TubeUniverse

/-! ## 3. Transfer to matched inventories in either sweep direction -/

namespace TubeUniverse

variable {k m : ℕ}

/-- Total inventory, including the shared background H. -/
noncomputable def inventory (H : ℝ → ℝ) (L α : Fin k → ℝ) (z : ℝ) : ℝ :=
  H z + ∑ i, L i * max z (α i)

theorem inventory_split (H : ℝ → ℝ) (L α : Fin k → ℝ) (z : ℝ) :
    inventory H L α z = H z + ((∑ i, L i * α i) + excess L α z) := by
  unfold inventory excess
  rw [← sum_add_distrib]
  apply congrArg (H z + ·)
  refine sum_congr rfl (fun i _ => ?_)
  rw [← mul_add, ← sub_self (α i), max_sub_sub_right]
  ring

theorem inventory_strict {H : ℝ → ℝ} {u : Set ℝ} {L : Fin k → ℝ}
    (hH : StrictMonoOn H u) (hL : ∀ i, 0 < L i) (α : Fin k → ℝ) :
    StrictMonoOn (inventory H L α) u := by
  intro x hx y hy h
  exact add_lt_add_of_lt_of_le (hH hx hy h)
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (max_le_max_right _ h.le) (hL i).le)

/-- At a matched supply the strict signs, including either orientation, agree.
Only the accessible density range u needs to satisfy monotonicity. -/
theorem matched_sign {H T : ℝ → ℝ} {u : Set ℝ} {L α β : Fin k → ℝ}
    (hH : StrictMonoOn H u) (hT : StrictAntiOn T u) (hL : ∀ i, 0 < L i)
    (heq : ∑ i, L i * α i = ∑ i, L i * β i) {x y : ℝ} (hx : x ∈ u) (hy : y ∈ u)
    (hm : inventory H L α x = inventory H L β y) (w : ℝ) :
    0 < w * (T x - T y) ↔ 0 < w * (excess L α y - excess L β y) := by
  have hF := inventory_strict hH hL α
  have hD : excess L α y - excess L β y = inventory H L α y - inventory H L α x := by
    rw [hm, inventory_split, inventory_split, heq]
    ring
  rw [hD, mul_pos_iff, mul_pos_iff, sub_pos, sub_pos, sub_neg, sub_neg,
    hT.lt_iff_lt hy hx, hT.lt_iff_lt hx hy, hF.lt_iff_lt hx hy, hF.lt_iff_lt hy hx]

/-- Alternation of signed samples, allowing either starting sign. -/
def Alternates (d : Fin m → ℝ) : Prop :=
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ j, 0 < s * (-1 : ℝ) ^ j.val * d j

theorem alternating_reverse {d : Fin m → ℝ} (hd : Alternates d) :
    Alternates (fun j => d j.rev) := by
  obtain ⟨s, hs, h⟩ := hd
  refine ⟨s * (-1 : ℝ)^(m-1), ?_, fun j => ?_⟩
  · rcases hs with rfl | rfl <;>
      rcases neg_one_pow_eq_or ℝ (m-1) with e | e <;> simp [e]
  · have e : m-1 = j.rev.val + j.val := by rw [Fin.val_rev]; omega
    have sq : (-1 : ℝ)^j.val * (-1 : ℝ)^j.val = 1 := by
      rcases neg_one_pow_eq_or ℝ j.val with e | e <;> simp [e]
    rw [e, pow_add, mul_assoc s, mul_assoc ((-1 : ℝ)^j.rev.val), sq, mul_one]
    exact h j.rev

/-- Observations may be taken while adding or withdrawing inventory.
There is no regular-spacing assumption and ties can be left out. -/
theorem matched_leads {H T : ℝ → ℝ} {u : Set ℝ} {L α β : Fin k → ℝ}
    (hH : StrictMonoOn H u) (hT : StrictAntiOn T u) (hL : ∀ i, 0 < L i)
    (heq : ∑ i, L i * α i = ∑ i, L i * β i)
    {M x y : Fin m → ℝ} (hx : ∀ j, x j ∈ u) (hy : ∀ j, y j ∈ u)
    (ha : ∀ j, inventory H L α (x j) = M j)
    (hb : ∀ j, inventory H L β (y j) = M j)
    (order : StrictMono M ∨ StrictAnti M)
    (hobs : Alternates (fun j => T (x j) - T (y j))) :
    ∃ z : Fin m → ℝ, AlternatingLeads L α β z := by
  have hG := inventory_strict hH hL β
  have hyord (i j : Fin m) : y i < y j ↔ M i < M j := by
    rw [← hG.lt_iff_lt (hy i) (hy j), hb i, hb j]
  obtain ⟨s, hs, h⟩ := hobs
  have alt : Alternates (fun j => excess L α (y j) - excess L β (y j)) :=
    ⟨s, hs, fun j => (matched_sign hH hT hL heq (hx j) (hy j)
      ((ha j).trans (hb j).symm) _).mp (h j)⟩
  rcases order with up | down
  · exact ⟨y, fun i j hij => (hyord i j).mpr (up hij), alt⟩
  · exact ⟨fun i => y i.rev, fun i j hij => (hyord i.rev j.rev).mpr
      (down (Fin.rev_strictAnti hij)), alternating_reverse alt⟩

/-- Both reversal limits for actual matched observations. -/
theorem matched_reversal_bounds {H T : ℝ → ℝ} {u : Set ℝ} {L α β : Fin k → ℝ}
    (hk : 2 ≤ k) (hH : StrictMonoOn H u) (hT : StrictAntiOn T u) (hL : ∀ i, 0 < L i)
    (heq : ∑ i, L i * α i = ∑ i, L i * β i)
    {M x y : Fin m → ℝ} (hx : ∀ j, x j ∈ u) (hy : ∀ j, y j ∈ u)
    (ha : ∀ j, inventory H L α (x j) = M j)
    (hb : ∀ j, inventory H L β (y j) = M j)
    (order : StrictMono M ∨ StrictAnti M)
    (hobs : Alternates (fun j => T (x j) - T (y j))) :
    m ≤ (properSlopes L α ∪ properSlopes L β).card ∧
    m - 1 ≤ 2 * k - 3 ∧ ((∃ c, ∀ i, L i = c) → m - 1 ≤ k - 2) := by
  obtain ⟨z, hz⟩ := matched_leads hH hT hL heq hx hy ha hb order hobs
  refine ⟨alternating_leads_le_properSlopes L α β hL heq z hz,
    general_reversal_bound L α β hk hL heq z hz, ?_⟩
  rintro ⟨c, hc⟩
  have e : L = fun _ => c := funext hc
  subst L
  exact equal_length_reversal_bound c (hL ⟨0, by omega⟩) α β hk heq z hz

end TubeUniverse

/-! ## 4. Construction tools for strict interior thresholds -/

namespace TubeUniverse

variable {k m : ℕ}

/-- Concrete sharpness: unequal minima on *every* site, strict unit-interval
bounds, equal total binding and a list of m alternating witnesses (m-1 switches). -/
def Attains (L : Fin k → ℝ) (m : ℕ) : Prop :=
  ∃ (α β : Fin k → ℝ) (z : Fin m → ℝ),
    (∀ i, α i ∈ Set.Ioo (0:ℝ) 1 ∧ β i ∈ Set.Ioo (0:ℝ) 1 ∧ α i ≠ β i) ∧
    (∀ j, z j ∈ Set.Ioo (0:ℝ) 1) ∧
    (∑ i, L i * α i = ∑ i, L i * β i) ∧ AlternatingLeads L α β z

private theorem shrink_excess (L α : Fin k → ℝ) (z : ℝ) {t : ℝ} (ht : 0 < t) :
    excess L (fun i => t * α i) (t*z) = t * excess L α z := by
  unfold excess
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm t, mul_max_of_nonneg _ _ ht.le, mul_zero, mul_sub]

/-- Positive scaling puts a construction in the open unit interval. -/
private theorem box_witness (L α β : Fin k → ℝ) (z : Fin m → ℝ)
    {b : ℝ} (hb : 0 < b)
    (hw : ∀ i, α i ∈ Set.Ioo (0:ℝ) b ∧ β i ∈ Set.Ioo (0:ℝ) b ∧ α i ≠ β i)
    (hz : ∀ j, z j ∈ Set.Ioo (0:ℝ) b)
    (heq : ∑ i, L i * α i = ∑ i, L i * β i)
    (halt : AlternatingLeads L α β z) : Attains L m := by
  have ht := inv_pos.mpr hb
  have unit {x : ℝ} (hx : x ∈ Set.Ioo (0:ℝ) b) : b⁻¹*x ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨mul_pos ht hx.1, by rw [inv_mul_lt_iff₀ hb, mul_one]; exact hx.2⟩
  refine ⟨fun i => b⁻¹*α i, fun i => b⁻¹*β i, fun j => b⁻¹*z j, ?_, fun j => unit (hz j), ?_, ?_⟩
  · intro i
    exact ⟨unit (hw i).1, unit (hw i).2.1,
      fun e => (hw i).2.2 (mul_left_cancel₀ ht.ne' e)⟩
  · simp only [mul_left_comm _ b⁻¹, ← Finset.mul_sum, heq]
  · obtain ⟨hm, s, hs, hp⟩ := halt
    refine ⟨fun i j hij => mul_lt_mul_of_pos_left (hm hij) ht, s, hs, fun j => ?_⟩
    rw [shrink_excess _ _ _ ht, shrink_excess _ _ _ ht, ← mul_sub, mul_left_comm _ b⁻¹]
    exact mul_pos ht (hp j)

/-- Sum a prefix by an explicit formula, with a zero tail. -/
private theorem prefix_sum {n p : ℕ} (hp : p ≤ n) (f g : ℕ → ℝ)
    (front : ∀ i, i < p → f i = g i) (back : ∀ i, p ≤ i → i < n → f i = 0) :
    ∑ i : Fin n, f i.val = ∑ i ∈ range p, g i := by
  rw [Fin.sum_univ_eq_sum_range f n]
  exact (sum_subset (range_mono hp)
    (fun i hi h => back i (le_of_not_gt (fun hlt => h (mem_range.mpr hlt)))
      (mem_range.mp hi))).symm.trans (sum_congr rfl (fun i hi => front i (mem_range.mp hi)))

private theorem rstep {i j : ℕ} (h : i < j) : (i:ℝ) + 1 ≤ (j:ℝ) := by
  exact_mod_cast h

end TubeUniverse

/-! ## 5. Equal-length examples for every wall count -/

namespace TubeUniverse

namespace EqualExample

/-- Prescribe alternating partial sums of the floor differences,
with zero at the two endpoints. -/
noncomputable def gap (k i : ℕ) : ℝ :=
  if i = 0 ∨ i = k then 0 else (-1 : ℝ)^(i - 1)

theorem gap_bounds (k i : ℕ) : -1 ≤ gap k i ∧ gap k i ≤ 1 := by
  unfold gap
  split
  · norm_num
  · rcases neg_one_pow_eq_or ℝ (i-1) with e | e <;> rw [e] <;> norm_num

theorem gap_ne {i k : ℕ} (hk : 2 ≤ k) (hi : i < k) : gap k i ≠ gap k (i+1) := by
  have nz : ∀ n : ℕ, (-1 : ℝ)^n ≠ 0 := fun n => pow_ne_zero _ (by norm_num)
  by_cases h : i = 0
  · subst i
    have h1 : 1 ≠ k := by omega
    simp [gap, h1]
  have ne : i ≠ k := by omega
  by_cases e : i + 1 = k
  · rw [gap, gap, if_neg (by omega), if_pos (Or.inr e)]
    exact nz _
  · rw [gap, gap, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
    have step : (-1:ℝ)^i = - (-1:ℝ)^(i-1) := by
      have r := pow_succ (-1:ℝ) (i - 1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i), mul_neg_one] at r
      exact r
    rw [step]
    intro he
    exact nz (i-1) (by linarith)

noncomputable def a (k i : ℕ) : ℝ := 4*(i:ℝ)+2+gap k i
noncomputable def b (k i : ℕ) : ℝ := 4*(i:ℝ)+2+gap k (i+1)

theorem equal_binding (k : ℕ) :
    ∑ i : Fin k, 1 * a k i.val = ∑ i : Fin k, 1 * b k i.val := by
  simp only [one_mul, Fin.sum_univ_eq_sum_range]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i ∈ range k, (gap k i - gap k (i+1)) :=
      sum_congr rfl (fun i _ => by unfold a b; ring)
    _ = 0 := by rw [sum_range_sub']; simp [gap]

theorem value {k j : ℕ} (hj : j+1 < k) :
    excess (fun _ : Fin k => 1) (fun i => a k i.val) (4*((j:ℝ)+1)) -
    excess (fun _ : Fin k => 1) (fun i => b k i.val) (4*((j:ℝ)+1)) = (-1:ℝ)^j := by
  let z : ℝ := 4*((j:ℝ)+1)
  unfold excess
  simp only [one_mul, ← sum_sub_distrib]
  let f (i : ℕ) := max (z - a k i) 0 - max (z - b k i) 0
  have front (i : ℕ) (h : i < j+1) : f i = gap k (i+1) - gap k i := by
    have hle : (i:ℝ) ≤ j := Nat.cast_le.mpr (by omega)
    have h1 := (gap_bounds k i).2
    have h2 := (gap_bounds k (i+1)).2
    unfold f a b z
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  have back (i : ℕ) (h : j+1 ≤ i) (_ : i < k) : f i = 0 := by
    have hle := rstep (show j < i by omega)
    have h1 := (gap_bounds k i).1
    have h2 := (gap_bounds k (i+1)).1
    unfold f a b z
    rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
  change ∑ i : Fin k, f i.val = _
  rw [prefix_sum hj.le f (fun i => gap k (i+1) - gap k i) front back, sum_range_sub]
  simp [gap, hj.ne]

end EqualExample

open EqualExample in
/-- For every k ≥ 2, k−1 strict leads are attainable on k equal-length walls. -/
theorem equal_length_sharp (k : ℕ) (hk : 2 ≤ k) :
    Attains (fun _ : Fin k => 1) (k - 1) := by
  refine box_witness (fun _ : Fin k => 1) (fun i => a k i.val) (fun i => b k i.val)
    (fun j : Fin (k-1) => 4*((j.val:ℝ)+1))
    (b := 4*(k:ℝ)) (by have := rstep (show 0 < k by omega); rw [Nat.cast_zero] at this; linarith)
    ?_ ?_ (equal_binding k) ?_
  · intro i
    have h := rstep i.isLt
    have hn := Nat.cast_nonneg (α := ℝ) i.val
    have g := gap_bounds k i.val
    have g' := gap_bounds k (i.val+1)
    simp only [a, b]
    exact ⟨⟨by linarith [g.1], by linarith [g.2]⟩,
      ⟨by linarith [g'.1], by linarith [g'.2]⟩,
      fun he => gap_ne hk i.isLt (add_left_cancel he)⟩
  · intro j
    have h := rstep (show j.val + 1 < k by omega)
    rw [Nat.cast_add_one] at h
    dsimp only
    exact ⟨by positivity, by linarith⟩
  · refine ⟨?_, 1, Or.inl rfl, fun j => ?_⟩
    · intro i j hij
      have hr : (i.val:ℝ) < j.val := Nat.cast_lt.mpr hij
      dsimp only
      linarith
    · rw [value (show j.val + 1 < k by omega)]
      rcases neg_one_pow_eq_or ℝ j.val with e | e <;> rw [e] <;> norm_num

end TubeUniverse

/-! ## 6. Unequal-length examples for every wall count -/

namespace TubeUniverse

namespace MixedExample

/-- One wall has length 1. The other n walls have length 2. -/
noncomputable def len (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) 1 (fun _ => 2)

noncomputable def a (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) (4*(n:ℝ)+1) (fun i => 4*(i.val:ℝ)+2)

noncomputable def b (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) 1 (fun i => 4*(i.val:ℝ)+4)

theorem len_pos (n : ℕ) (i : Fin (n+1)) : 0 < len n i := by
  refine Fin.cases ?_ (fun j => ?_) i <;> norm_num [len]

theorem equal_binding (n : ℕ) :
    ∑ i, len n i * a n i = ∑ i, len n i * b n i := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, Fin.sum_univ_succ]
  simp only [len, a, b, Fin.cons_zero, Fin.cons_succ]
  have eq (i : Fin n) : 2 * (4*(i.val:ℝ)+2) - 2 * (4*(i.val:ℝ)+4) = -4 := by ring
  simp only [eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- At the sample heights the long walls before r contribute 4 each.
The remaining long walls contribute zero. -/
theorem long_value {n r : ℕ} (hr : r ≤ n) {z : ℝ}
    (lo : 4*(r:ℝ) ≤ z) (hi : z ≤ 4*(r:ℝ)+2) :
    (∑ i : Fin n, 2 * max (z - (4*(i.val:ℝ)+2)) 0) -
    (∑ i : Fin n, 2 * max (z - (4*(i.val:ℝ)+4)) 0) = 4*(r:ℝ) := by
  let f (i : ℕ) := 2 * max (z - (4*(i:ℝ)+2)) 0 - 2 * max (z - (4*(i:ℝ)+4)) 0
  have front (i : ℕ) (h : i < r) : f i = 4 := by
    have := rstep h
    unfold f
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  have back (i : ℕ) (h : r ≤ i) (_ : i < n) : f i = 0 := by
    have : (r:ℝ) ≤ i := Nat.cast_le.mpr h
    unfold f
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rw [← sum_sub_distrib]
  change ∑ i : Fin n, f i.val = _
  rw [prefix_sum hr f (fun _ => 4) front back, sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem value {n j : ℕ} (hj : j < 2*n) :
    excess (len n) (a n) (2*(j:ℝ)+2) - excess (len n) (b n) (2*(j:ℝ)+2) =
      -(-1:ℝ)^j := by
  let z : ℝ := 2*(j:ℝ)+2
  have hj' := rstep hj
  push_cast at hj'
  have pos : 0 ≤ z - 1 := by unfold z; linarith [Nat.cast_nonneg (α := ℝ) j]
  have neg : z - (4*(n:ℝ)+1) ≤ 0 := by unfold z; linarith
  unfold excess
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [len, a, b, Fin.cons_zero, Fin.cons_succ, one_mul]
  rw [max_eq_left pos, max_eq_right neg]
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow]
    obtain ⟨p, hp⟩ := he
    have e : z = 4*(p:ℝ)+2 := by unfold z; rw [hp, Nat.cast_add]; ring
    have h := long_value (n := n) (r := p) (by omega) (z := z) (by linarith) e.le
    unfold z at e h ⊢
    linarith
  · rw [ho.neg_one_pow]
    obtain ⟨p, hp⟩ := ho
    have e : z = 4*((p+1:ℕ):ℝ) := by unfold z; rw [hp]; push_cast; ring
    have h := long_value (n := n) (r := p+1) (by omega) (z := z) e.ge (by linarith)
    unfold z at e h ⊢
    linarith

theorem witness (n : ℕ) (hn : 0 < n) : Attains (len n) (2*n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  refine box_witness (len n) (a n) (b n) (fun j : Fin (2*n) => 2*(j.val:ℝ)+2)
    (b := 4*(n:ℝ)+2) (by positivity) ?_ ?_ (equal_binding n) ?_
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [a, b, Fin.cons_zero, Set.mem_Ioo]
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith⟩
    · have := rstep j.isLt
      simp only [a, b, Fin.cons_succ, Set.mem_Ioo]
      refine ⟨⟨by positivity, by linarith⟩, ⟨by positivity, by linarith⟩, by linarith⟩
  · intro i
    have h := rstep i.isLt
    push_cast at h
    dsimp only
    exact ⟨by positivity, by linarith⟩
  · refine ⟨?_, -1, Or.inr rfl, fun j => ?_⟩
    · intro i j hij
      have hr : (i.val:ℝ) < j.val := Nat.cast_lt.mpr hij
      dsimp only
      linarith
    · rw [value j.isLt]
      rcases neg_one_pow_eq_or ℝ j.val with e | e <;> rw [e] <;> norm_num

end MixedExample

/-- The general bound is best possible. The witness uses a single short
wall and k−1 long walls, and its samples and thresholds all lie in (0,1). -/
theorem general_sharp (k : ℕ) (hk : 2 ≤ k) :
    ∃ L : Fin k → ℝ, (∀ i, 0 < L i) ∧ Attains L (2*k - 2) := by
  cases k with
  | zero => omega
  | succ n =>
    rw [show 2*(n+1)-2 = 2*n by omega]
    exact ⟨MixedExample.len n, MixedExample.len_pos n, MixedExample.witness n (by omega)⟩

end TubeUniverse

/-! ## 7. Sharpness at matched inventories -/

namespace TubeUniverse

variable {k m : ℕ}

/-- Existence of a matched experiment for the constructed pattern in
density coordinates. Supplies here are listed in strictly increasing order. -/
def MatchedAttains (H T : ℝ → ℝ) (L : Fin k → ℝ) (m : ℕ) : Prop :=
  ∃ (α β : Fin k → ℝ) (M x y : Fin m → ℝ),
    (∀ i, α i ∈ Set.Ioo (0:ℝ) 1 ∧ β i ∈ Set.Ioo (0:ℝ) 1 ∧ α i ≠ β i) ∧
    (∑ i, L i * α i = ∑ i, L i * β i) ∧
    StrictMono M ∧
    (∀ j, x j ∈ Set.Ioo (0:ℝ) 1 ∧ y j ∈ Set.Ioo (0:ℝ) 1 ∧
      inventory H L α (x j) = M j ∧ inventory H L β (y j) = M j) ∧
    Alternates (fun j => T (x j) - T (y j))

/-- Continuity ensures a matching sample in the other preparation by the
intermediate value theorem. The upper bounds need no such existence premise. -/
theorem Attains.toMatched {L : Fin k → ℝ} {H T : ℝ → ℝ} (h : Attains L m)
    (hL : ∀ i, 0 < L i) (hH : StrictMonoOn H (Set.Icc 0 1))
    (hC : ContinuousOn H (Set.Icc 0 1)) (hT : StrictAntiOn T (Set.Icc 0 1)) :
    MatchedAttains H T L m := by
  obtain ⟨α, β, z, hw, hz, heq, hm, s, hs, hp⟩ := h
  let F := inventory H L α
  let G := inventory H L β
  have hc : ContinuousOn F (Set.Icc 0 1) := by
    apply hC.add
    exact continuousOn_finset_sum univ fun i _ =>
      (continuous_const.mul (continuous_id.max continuous_const)).continuousOn
  have e0 : F 0 = G 0 := by
    have a (i) := (hw i).1.1.le
    have b (i) := (hw i).2.1.1.le
    simp only [F, G, inventory, max_eq_right (a _), max_eq_right (b _), heq]
  have e1 : F 1 = G 1 := by
    have a (i) := (hw i).1.2.le
    have b (i) := (hw i).2.1.2.le
    simp only [F, G, inventory, max_eq_left (a _), max_eq_left (b _)]
  have hz' (j) : z j ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self (hz j)
  have hg := inventory_strict hH hL β
  have ex (j) : ∃ x ∈ Set.Ioo (0:ℝ) 1, F x = G (z j) := by
    apply intermediate_value_Ioo zero_le_one hc
    rw [e0, e1]
    exact ⟨hg (Set.left_mem_Icc.mpr zero_le_one) (hz' j) (hz j).1,
      hg (hz' j) (Set.right_mem_Icc.mpr zero_le_one) (hz j).2⟩
  choose x hx he using ex
  refine ⟨α, β, (fun j => G (z j)), x, z, hw, heq,
    fun i j hij => hg (hz' i) (hz' j) (hm hij),
    fun j => ⟨hx j, hz j, he j, rfl⟩, s, hs, fun j => ?_⟩
  exact (matched_sign hH hT hL heq (Set.Ioo_subset_Icc_self (hx j))
    (hz' j) (he j) _).mpr (hp j)

theorem matched_sharp {H T : ℝ → ℝ} (hk : 2 ≤ k)
    (hH : StrictMonoOn H (Set.Icc 0 1)) (hC : ContinuousOn H (Set.Icc 0 1))
    (hT : StrictAntiOn T (Set.Icc 0 1)) :
    (∃ L : Fin k → ℝ, (∀ i, 0 < L i) ∧ MatchedAttains H T L (2*k - 2)) ∧
    MatchedAttains H T (fun _ : Fin k => 1) (k - 1) := by
  obtain ⟨L,hL,h⟩ := general_sharp k hk
  exact ⟨⟨L, hL, h.toMatched hL hH hC hT⟩,
    (equal_length_sharp k hk).toMatched (fun _ => one_pos) hH hC hT⟩

end TubeUniverse

/-! ## 8. Two-wall dominance with fixed amounts -/

namespace TubeUniverse.TwoWall

/- The lengths are x and y. A holds (u+d,v), B holds (u,v+d).
The two preparations have the same total. Floors are amounts divided by lengths. -/
noncomputable def clip (d t : ℝ) : ℝ := min d (max t 0)

noncomputable def delta (x y u v d z : ℝ) : ℝ :=
  clip d (y*z-v) - clip d (x*z-u)

variable {x y u v d : ℝ}

private theorem one_wall (hx : 0 < x) (hd : 0 < d) (u z : ℝ) :
    x * max (z - u/x) 0 - x * max (z - (u+d)/x) 0 = clip d (x*z-u) := by
  rw [mul_max_of_nonneg _ _ hx.le, mul_max_of_nonneg _ _ hx.le, mul_zero, mul_sub,
    mul_sub, mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hx.ne']
  unfold clip
  by_cases h : x*z-u ≤ d
  · rw [max_eq_right (show x*z-(u+d) ≤ 0 by linarith), sub_zero, min_eq_right (max_le h hd.le)]
  · rw [max_eq_left (show 0 ≤ x*z-u by linarith),
      max_eq_left (show 0 ≤ x*z-(u+d) by linarith), min_eq_left (by linarith)]
    ring

theorem delta_eq_excess (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (u v z : ℝ) :
    delta x y u v d z =
    excess ![x,y] ![(u+d)/x,v/y] z - excess ![x,y] ![u/x,(v+d)/y] z := by
  unfold delta
  rw [← one_wall hy hd v z, ← one_wall hx hd u z]
  simp only [excess, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem readout_iff {H T : ℝ → ℝ} {I : Set ℝ}
    (hH : StrictMonoOn H I) (hT : StrictAntiOn T I)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) {zA zB : ℝ} (ha : zA ∈ I) (hb : zB ∈ I)
    (hm : inventory H ![x,y] ![(u+d)/x,v/y] zA = inventory H ![x,y] ![u/x,(v+d)/y] zB)
    (s : ℝ) :
    0 < s * (T zA - T zB) ↔ 0 < s * delta x y u v d zB := by
  rw [delta_eq_excess hx hy hd]
  have hL : ∀ i, 0 < (![x,y] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨hx,hy⟩
  apply matched_sign hH hT hL _ ha hb hm
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hy.ne']
  ring

/-- Ordering both ends of the two activation intervals suffices for dominance. -/
private theorem clip_order (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (lo : y*u ≤ x*v) (hi : y*(u+d) ≤ x*(v+d)) (z : ℝ) :
    clip d (y*z-v) ≤ clip d (x*z-u) := by
  let t := clip d (y*z-v)
  have ht : 0 ≤ t := le_min hd.le (le_max_right _ _)
  have td : t ≤ d := min_le_left _ _
  refine le_min td ?_
  by_cases h : y*z-v ≤ 0
  · refine le_trans (min_le_right d _) ?_
    rw [max_eq_right h]
    exact le_max_right _ _
  have he : t ≤ y*z-v := (min_le_right d _).trans
    (max_eq_left (le_of_not_ge h)).le
  have bound : y*(u+t) ≤ x*(v+t) := by
    rcases le_total y x with le | le
    · linarith only [lo, mul_nonneg (sub_nonneg.mpr le) ht]
    · linarith only [hi, mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr td)]
  apply le_trans _ (le_max_left _ _)
  have below := mul_le_mul_of_nonneg_left (show v+t ≤ y*z by linarith) hx.le
  have q : u+t ≤ x*z := le_of_mul_le_mul_left (by linarith only [bound,below]) hy
  change t ≤ _
  linarith

/-- Exact upper boundary for the regime where B is never weaker. -/
theorem B_never_weaker_iff (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (huv : u < v)
    (hd : 0 < d) :
    (∀ z, delta x y u v d z ≤ 0) ↔ (u+d)/(v+d) ≤ x/y := by
  have hv := hu.trans huv
  rw [div_le_div_iff₀ (add_pos hv hd) hy]
  constructor
  · intro h
    by_contra! bad
    have he := h ((v+d)/y)
    unfold delta clip at he
    rw [mul_div_cancel₀ _ hy.ne', add_sub_cancel_left, max_eq_left hd.le, min_self] at he
    have less : x*((v+d)/y) < u+d := by
      rw [← mul_div_assoc]
      exact (div_lt_iff₀ hy).mpr bad
    have hm : max (x*((v+d)/y)-u) 0 < d := max_lt (by linarith) hd
    exact (not_le_of_gt (min_lt_of_right_lt hm)) (sub_nonpos.mp he)
  · intro e z
    have lo : y*u ≤ x*v := by
      rcases le_total y x with h | h
      · exact (mul_le_mul_of_nonneg_right h hu.le).trans (mul_le_mul_of_nonneg_left huv.le hx.le)
      · linarith only [e, mul_nonneg (sub_nonneg.mpr h) hd.le]
    exact sub_nonpos.mpr (clip_order hx hy hd lo (by linarith) z)

/-- Exact lower boundary for the regime where A is never weaker. -/
theorem A_never_weaker_iff (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (huv : u < v)
    (hd : 0 < d) :
    (∀ z, 0 ≤ delta x y u v d z) ↔ x/y ≤ u/v := by
  have hv := hu.trans huv
  rw [div_le_div_iff₀ hy hv]
  constructor
  · intro h
    by_contra! bad
    have he := h (v/y)
    unfold delta clip at he
    rw [mul_div_cancel₀ _ hy.ne', sub_self, max_self, min_eq_right hd.le] at he
    have more : u < x*(v/y) := by
      rw [← mul_div_assoc]
      exact (lt_div_iff₀ hy).mpr bad
    have hm : 0 < min d (max (x*(v/y)-u) 0) :=
      lt_min hd (lt_of_lt_of_le (sub_pos.mpr more) (le_max_left _ _))
    exact (not_le_of_gt hm) (sub_nonneg.mp he)
  · intro e z
    have hxy : x ≤ y := by
      apply le_of_mul_le_mul_right _ hv
      linarith only [e, mul_le_mul_of_nonneg_right huv.le hy.le]
    exact sub_nonneg.mpr (clip_order hy hx hd (by linarith)
      (by linarith only [e,mul_nonneg (sub_nonneg.mpr hxy) hd.le]) z)

/-- Inside the open window there are two explicit densities with opposite
strict signs. Both must be accessible to use them as observations. -/
theorem strict_window (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (huv : u < v)
    (hd : 0 < d) :
    ((∃ z, delta x y u v d z < 0) ∧ (∃ z, 0 < delta x y u v d z)) ↔
    u/v < x/y ∧ x/y < (u+d)/(v+d) := by
  rw [← not_le, ← not_le (a := (u+d)/(v+d)),
    ← A_never_weaker_iff hx hy hu huv hd, ← B_never_weaker_iff hx hy hu huv hd]
  simp

end TubeUniverse.TwoWall

/-! ## 9. The two strict sign intervals and the unique switch -/

namespace TubeUniverse.TwoWall

variable {x y u v d : ℝ}

private theorem clip_lt {a b : ℝ} (hd : 0 < d) :
    clip d a < clip d b ↔ a < d ∧ 0 < b ∧ a < b := by
  unfold clip
  constructor
  · intro h
    have e : min d (max a 0) < d := h.trans_le (min_le_left _ _)
    have f : max a 0 < d := (min_lt_iff.mp e).resolve_left (lt_irrefl _)
    rw [min_eq_right f.le] at h
    have g := h.trans_le (min_le_right _ _)
    have p := (lt_max_iff.mp g).resolve_right (not_lt.mpr (le_max_right a 0))
    exact ⟨(le_max_left _ _).trans_lt f, (le_max_right _ _).trans_lt p,
      (le_max_left _ _).trans_lt p⟩
  · rintro ⟨ha, hb, hab⟩
    rw [max_eq_left hb.le]
    exact (min_le_right _ _).trans_lt (lt_min (max_lt ha hd) (max_lt hab hb))

/-- If both leads can occur, the switch is interior to both ramps. -/
theorem crossing_order (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (huv : u < v)
    (hd : 0 < d) (lo : u/v < x/y) (hi : x/y < (u+d)/(v+d)) :
    x < y ∧ u/x < v/y ∧ v/y < (v-u)/(y-x) ∧
    (v-u)/(y-x) < (v+d)/y ∧ (v+d)/y < (u+d)/x := by
  have hv := hu.trans huv
  rw [div_lt_div_iff₀ hv hy] at lo
  rw [div_lt_div_iff₀ hy (add_pos hv hd)] at hi
  have hxy : x < y := lt_of_mul_lt_mul_right
    (show x*(v+d) < y*(v+d) by linarith only [hi,mul_lt_mul_of_pos_right huv hy]) (add_pos hv hd).le
  have hp := sub_pos.mpr hxy
  refine ⟨hxy, (div_lt_div_iff₀ hx hy).mpr (by linarith only [lo]), (div_lt_div_iff₀ hy hp).mpr ?_,
    (div_lt_div_iff₀ hp hy).mpr ?_, (div_lt_div_iff₀ hy hx).mpr ?_⟩ <;> linarith only [lo, hi]

/-- On increasing z, B leads before the switch, A after it. The biconditionals
exclude all other strict signs, including the low and high plateaus. -/
theorem sign_intervals (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (huv : u < v)
    (hd : 0 < d) (lo : u/v < x/y) (hi : x/y < (u+d)/(v+d)) (z : ℝ) :
    (delta x y u v d z < 0 ↔ u/x < z ∧ z < (v-u)/(y-x)) ∧
    (0 < delta x y u v d z ↔ (v-u)/(y-x) < z ∧ z < (u+d)/x) := by
  obtain ⟨hxy, _, l, r, _⟩ := crossing_order hx hy hu huv hd lo hi
  have hp := sub_pos.mpr hxy
  unfold delta
  rw [sub_neg, sub_pos, clip_lt hd, clip_lt hd]
  constructor
  · constructor
    · rintro ⟨_,h₁,h₂⟩
      exact ⟨(div_lt_iff₀ hx).mpr (by linarith), (lt_div_iff₀ hp).mpr (by linarith)⟩
    · rintro ⟨h₁,h₂⟩
      have e := (lt_div_iff₀ hy).mp (h₂.trans r)
      rw [div_lt_iff₀ hx] at h₁
      rw [lt_div_iff₀ hp] at h₂
      exact ⟨by linarith, by linarith, by linarith⟩
  · constructor
    · rintro ⟨h₁,_,h₂⟩
      exact ⟨(div_lt_iff₀ hp).mpr (by linarith), (lt_div_iff₀ hx).mpr (by linarith)⟩
    · rintro ⟨h₁,h₂⟩
      have e := (div_lt_iff₀ hy).mp (l.trans h₁)
      rw [div_lt_iff₀ hp] at h₁
      rw [lt_div_iff₀ hx] at h₂
      exact ⟨by linarith, by linarith, by linarith⟩

end TubeUniverse.TwoWall

/-! ## 10. Certified bounds for the December geometry -/

namespace TubeUniverse.TwoWall

/- Held amounts from the December paired test in units of ρ b.
Lengths are in units of b and densities are in units of ρ. -/
noncomputable def r0 : ℝ := Real.sqrt 3 - 1
noncomputable def baseRight : ℝ := r0 / 10
noncomputable def baseLeft : ℝ := (5 - 4*r0) / 10
noncomputable def transfer : ℝ := 8*r0 / 10

private theorem r0_bounds :
    (7320508075:ℝ)/10000000000 < r0 ∧ r0 < (7320508076:ℝ)/10000000000 := by
  have lo : (17320508075:ℝ)/10000000000 < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hi : Real.sqrt 3 < (17320508076:ℝ)/10000000000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold r0
  constructor <;> linarith

theorem control_inputs :
    0 < baseRight ∧ baseRight < baseLeft ∧ 0 < transfer := by
  obtain ⟨lo,hi⟩ := r0_bounds
  unfold baseRight baseLeft transfer
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem control_window {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ((∃ z, delta x y baseRight baseLeft transfer z < 0) ∧
     (∃ z, 0 < delta x y baseRight baseLeft transfer z)) ↔
    baseRight/baseLeft < x/y ∧ x/y < (baseRight+transfer)/(baseLeft+transfer) := by
  obtain ⟨hu,huv,hd⟩ := control_inputs
  exact strict_window hx hy hu huv hd

/-- Rational brackets, including the reciprocal needed when y alone varies. -/
theorem control_certificates :
    (83101518:ℝ)/100000000 < (baseRight+transfer)/(baseLeft+transfer) ∧
    (baseRight+transfer)/(baseLeft+transfer) < (83101519:ℝ)/100000000 ∧
    (120334744:ℝ)/100000000 < (baseLeft+transfer)/(baseRight+transfer) ∧
    (baseLeft+transfer)/(baseRight+transfer) < (120334745:ℝ)/100000000 ∧
    (35334103:ℝ)/100000000 < baseRight/baseLeft ∧
    baseRight/baseLeft < (35334104:ℝ)/100000000 := by
  obtain ⟨hu,huv,hd⟩ := control_inputs
  have hv := hu.trans huv
  rw [lt_div_iff₀ (add_pos hv hd), div_lt_iff₀ (add_pos hv hd),
    lt_div_iff₀ (add_pos hu hd), div_lt_iff₀ (add_pos hu hd),
    lt_div_iff₀ hv, div_lt_iff₀ hv]
  obtain ⟨lo,hi⟩ := r0_bounds
  unfold baseRight baseLeft transfer
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

end TubeUniverse.TwoWall

/-! ## 11. The two control predictions -/

namespace TubeUniverse.TwoWall

/-- At equal lengths B never pulls less in this control. -/
theorem equal_control (z : ℝ) : delta 1 1 baseRight baseLeft transfer z ≤ 0 := by
  obtain ⟨hu,huv,hd⟩ := control_inputs
  apply (B_never_weaker_iff one_pos one_pos hu huv hd).mpr _ z
  rw [div_one, div_le_iff₀ (add_pos (hu.trans huv) hd)]
  linarith

/-- At the original unequal lengths, in units of initial density, the
unique reversal is at 1/2. The leader on withdrawal is A, then B. -/
theorem mixed_control (z : ℝ) :
    (delta r0 1 baseRight baseLeft transfer z < 0 ↔ (1:ℝ)/10 < z ∧ z < 1/2) ∧
    (0 < delta r0 1 baseRight baseLeft transfer z ↔ (1:ℝ)/2 < z ∧ z < 9/10) := by
  obtain ⟨hu,huv,hd⟩ := control_inputs
  obtain ⟨lo,hi⟩ := r0_bounds
  obtain ⟨c₁,_,_,_,_,c₂⟩ := control_certificates
  have hx : 0 < r0 := by linarith only [lo]
  have lower : baseRight/baseLeft < r0/1 := by linarith only [c₂,lo]
  have upper : r0/1 < (baseRight+transfer)/(baseLeft+transfer) := by linarith only [c₁,hi]
  have a : baseRight/r0 = 1/10 := by
    rw [div_eq_iff hx.ne']
    unfold baseRight
    ring
  have b : (baseLeft-baseRight)/(1-r0) = 1/2 := by
    rw [div_eq_iff (show 1-r0 ≠ 0 by linarith only [hi])]
    unfold baseLeft baseRight
    ring
  have c : (baseRight+transfer)/r0 = 9/10 := by
    rw [div_eq_iff hx.ne']
    unfold baseRight transfer
    ring
  rw [← a, ← b, ← c]
  exact sign_intervals hx one_pos hu huv hd lower upper z

end TubeUniverse.TwoWall

/-! ## 12. Density and withdrawal in the five-wall example -/

namespace TubeUniverse.TwoWall

/-- Remove the common bath offset and divide inventory by ρ b.
The three unchanged long walls contribute 3z and the bath contributes wz. -/
noncomputable def background (w z : ℝ) := (3+w)*z
noncomputable def capacity (w : ℝ) := r0 + 4 + w
noncomputable def switchFraction (w : ℝ) := 1/2 - (2*r0/5)/capacity w

theorem mixed_withdrawal {w f z : ℝ} (hw : 0 ≤ w)
    (hm : inventory (background w) ![r0,1] ![baseRight/r0,baseLeft+transfer] z =
      (1-f)*capacity w) :
    (z < 1/2 ↔ switchFraction w < f) ∧
    (1/2 < z ↔ f < switchFraction w) := by
  have hpos : 0 < r0 := by linarith [r0_bounds.1]
  have hc : 0 < capacity w := by unfold capacity; linarith
  let G := inventory (background w) ![r0,1] ![baseRight/r0,baseLeft+transfer]
  have hH : StrictMonoOn (background w) Set.univ :=
    fun _ _ _ _ h => mul_lt_mul_of_pos_left h (by linarith)
  have hl : ∀ i, 0 < (![r0,1] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨hpos,one_pos⟩
  have hg : StrictMonoOn G Set.univ := inventory_strict hH hl _
  have e : G (1/2) = (1-switchFraction w)*capacity w := by
    have a : baseRight/r0 ≤ 1/2 := (div_le_iff₀ hpos).mpr (by unfold baseRight; linarith)
    have b : 1/2 ≤ baseLeft+transfer := by unfold baseLeft transfer; linarith
    simp only [G, inventory, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      max_eq_left a, max_eq_right b, switchFraction, background]
    unfold baseLeft transfer
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hc.ne']
    unfold capacity
    ring
  change G z = _ at hm
  rw [← hg.lt_iff_lt (Set.mem_univ z) (Set.mem_univ (1/2)),
      ← hg.lt_iff_lt (Set.mem_univ (1/2)) (Set.mem_univ z), e, hm,
      mul_lt_mul_iff_of_pos_right hc, mul_lt_mul_iff_of_pos_right hc]
  constructor <;> constructor <;> intro h <;> linarith only [h]

/-- The plotted case has bath compliance 2 and length unit 4/√3. -/
theorem withdrawal_certificate :
    (44769268:ℝ)/100000000 < switchFraction (Real.sqrt 3/2) ∧
    switchFraction (Real.sqrt 3/2) < (44769269:ℝ)/100000000 := by
  obtain ⟨l,h⟩ := r0_bounds
  have e : Real.sqrt 3/2 = (r0+1)/2 := by unfold r0; ring
  have hc : 0 < capacity ((r0+1)/2) := by unfold capacity; linarith
  rw [e, switchFraction, lt_sub_comm, sub_lt_comm, div_lt_iff₀ hc, lt_div_iff₀ hc]
  unfold capacity
  constructor <;> linarith only [l,h]

end TubeUniverse.TwoWall

/-! ## 13. The unit-density protocol and its two endpoints -/

namespace TubeUniverse.TwoWall

variable {x y u v d : ℝ}

/-- In each slot only the larger of the two minimum densities needs checking. -/
def Fits (x y u v d : ℝ) : Prop := (u+d)/x ≤ 1 ∧ (v+d)/y ≤ 1

theorem fits_iff (hx : 0 < x) (hy : 0 < y) :
    Fits x y u v d ↔ u+d ≤ x ∧ v+d ≤ y := by
  simp only [Fits, div_le_iff₀ hx, div_le_iff₀ hy, one_mul]

noncomputable def stockA (H : ℝ → ℝ) (x y u v d : ℝ) :=
  inventory H ![x,y] ![(u+d)/x,v/y]

noncomputable def stockB (H : ℝ → ℝ) (x y u v d : ℝ) :=
  inventory H ![x,y] ![u/x,(v+d)/y]

/-- Both preparations must hit the prescribed initial supply at z = 1.
Just requiring their two stocks to agree would be weaker. -/
theorem common_start_iff (H : ℝ → ℝ) (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) :
    (stockA H x y u v d 1 = H 1 + (x+y) ∧
     stockB H x y u v d 1 = H 1 + (x+y)) ↔ Fits x y u v d := by
  rw [fits_iff hx hy]
  simp only [stockA, stockB, inventory, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_max_of_nonneg _ _ hx.le, mul_max_of_nonneg _ _ hy.le,
    mul_one, mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hy.ne', add_right_inj]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · linarith only [a,le_max_right x (u+d),le_max_left y v]
    · linarith only [b,le_max_right y (v+d),le_max_left x u]
  · rintro ⟨a,b⟩
    rw [max_eq_left a, max_eq_left b, max_eq_left (show v ≤ y by linarith),
      max_eq_left (show u ≤ x by linarith)]
    exact ⟨rfl,rfl⟩

theorem common_end (H : ℝ → ℝ) (hx : 0 < x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) :
    stockA H x y u v d 0 = stockB H x y u v d 0 := by
  simp only [stockA, stockB, inventory, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, max_eq_right (div_pos hu hx).le, max_eq_right (div_pos hv hy).le,
    max_eq_right (div_pos (add_pos hu hd) hx).le, max_eq_right (div_pos (add_pos hv hd) hy).le,
    mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hy.ne']
  ring

/-- Two opposite strict signs inside (0,1), ordered by increasing density.
Feasibility is part of this statement, even when an invalid setup happens
to exhibit both signs below unit density. -/
def UnitSwitch (x y u v d : ℝ) : Prop :=
  Fits x y u v d ∧ ∃ l h : ℝ, l ∈ Set.Ioo (0:ℝ) 1 ∧ h ∈ Set.Ioo (0:ℝ) 1 ∧
    l < h ∧ delta x y u v d l < 0 ∧ 0 < delta x y u v d h

theorem unit_window (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (huv : u < v)
    (hd : 0 < d) :
    UnitSwitch x y u v d ↔
    (u+d ≤ x ∧ v+d ≤ y) ∧ u/v < x/y ∧ x/y < (u+d)/(v+d) := by
  constructor
  · rintro ⟨fit,l,h,_,_,_,hl,hh⟩
    exact ⟨(fits_iff hx hy).mp fit, (strict_window hx hy hu huv hd).mp ⟨⟨l,hl⟩,⟨h,hh⟩⟩⟩
  · rintro ⟨cap,lo,hi⟩
    have fit : Fits x y u v d := (fits_iff hx hy).mpr cap
    obtain ⟨_,a,b,c,e⟩ := crossing_order hx hy hu huv hd lo hi
    have high := e.trans_le fit.1
    have low := div_pos (hu.trans huv) hy
    have ord := b.trans c
    refine ⟨fit,v/y,(v+d)/y,⟨low,ord.trans high⟩,⟨low.trans ord,high⟩,ord,?_,?_⟩
    · exact (sign_intervals hx hy hu huv hd lo hi _).1.mpr ⟨a,b⟩
    · exact (sign_intervals hx hy hu huv hd lo hi _).2.mpr ⟨c,e⟩

/-- A pure swap of any two minima on equal lengths leaves the inventory
curve unchanged. This includes the case outside the strict assumption u < v. -/
theorem swap_inventory (H : ℝ → ℝ) (c a b : ℝ) :
    inventory H ![c,c] ![a,b] = inventory H ![c,c] ![b,a] := by
  funext z
  simp only [inventory, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem swap_tie {H : ℝ → ℝ} {I : Set ℝ} {c a b zA zB : ℝ}
    (hc : 0 < c) (hH : StrictMonoOn H I) (ha : zA ∈ I) (hb : zB ∈ I)
    (hm : inventory H ![c,c] ![a,b] zA = inventory H ![c,c] ![b,a] zB)
    (T : ℝ → ℝ) : T zA = T zB := by
  have hL : ∀ i, 0 < (![c,c] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨hc,hc⟩
  rw [swap_inventory H c a b] at hm
  exact congrArg T ((inventory_strict hH hL ![b,a]).injOn ha hb hm)

/-- An overfilled first wall with an admissible second one makes the
initial stocks strictly different. Restricting the sweep cannot repair it. -/
theorem invalid_short_start (H : ℝ → ℝ) (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (short : x < u+d) (ok : v+d ≤ y) :
    stockB H x y u v d 1 < stockA H x y u v d 1 := by
  simp only [stockA, stockB, inventory, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_max_of_nonneg _ _ hx.le, mul_max_of_nonneg _ _ hy.le,
    mul_one, mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hy.ne']
  rw [max_eq_left ok, max_eq_left (show v ≤ y by linarith), max_eq_right short.le]
  have e : max x u < u+d := max_lt short (by linarith)
  linarith only [e]

theorem delta_swap (c u d z : ℝ) : delta c c u u d z = 0 := by
  exact sub_self _

end TubeUniverse.TwoWall

/-! ## 14. Realization on the common supply range -/

namespace TubeUniverse.TwoWall

variable {x y u v d : ℝ} {H T : ℝ → ℝ}

/-- For every interior density in B there is a matching interior density
in A. Continuity is used here to establish existence. -/
theorem interior_match (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (hd : 0 < d) (fit : Fits x y u v d)
    (hH : StrictMonoOn H (Set.Icc 0 1)) (hc : ContinuousOn H (Set.Icc 0 1))
    {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    ∃ a ∈ Set.Ioo (0:ℝ) 1, stockA H x y u v d a = stockB H x y u v d z := by
  have ca : ContinuousOn (stockA H x y u v d) (Set.Icc 0 1) := by
    apply hc.add
    exact continuousOn_finset_sum univ fun i _ =>
      (continuous_const.mul (continuous_id.max continuous_const)).continuousOn
  have hl : ∀ i, 0 < (![x,y] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨hx,hy⟩
  have hg : StrictMonoOn (stockB H x y u v d) (Set.Icc 0 1) := inventory_strict hH hl _
  have start := (common_start_iff H hx hy hd).mpr fit
  have z' := Set.Ioo_subset_Icc_self hz
  apply intermediate_value_Ioo zero_le_one ca
  rw [common_end H hx hy hu hv hd, start.1.trans start.2.symm]
  exact ⟨hg (Set.left_mem_Icc.mpr zero_le_one) z' hz.1,
    hg z' (Set.right_mem_Icc.mpr zero_le_one) hz.2⟩

/-- Start at the prescribed common supply. At two increasing matched
supplies strictly inside the range, B leads first, then A. The order of
leaders is reversed during withdrawal. -/
def MatchedSwitch (H T : ℝ → ℝ) (x y u v d : ℝ) : Prop :=
  stockA H x y u v d 1 = H 1 + (x+y) ∧
  stockB H x y u v d 1 = H 1 + (x+y) ∧
  ∃ a l b h : ℝ, a ∈ Set.Ioo (0:ℝ) 1 ∧ l ∈ Set.Ioo (0:ℝ) 1 ∧
    b ∈ Set.Ioo (0:ℝ) 1 ∧ h ∈ Set.Ioo (0:ℝ) 1 ∧
    stockA H x y u v d a = stockB H x y u v d l ∧
    stockA H x y u v d b = stockB H x y u v d h ∧
    stockB H x y u v d l < stockB H x y u v d h ∧ T a < T l ∧ T h < T b

/-- Exact equivalence for the unit-start protocol with a continuous
background. The left side refers only to stocks, domains, and pulls. -/
theorem matched_unit_window (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (huv : u < v) (hd : 0 < d)
    (hH : StrictMonoOn H (Set.Icc 0 1)) (hc : ContinuousOn H (Set.Icc 0 1))
    (hT : StrictAntiOn T (Set.Icc 0 1)) :
    MatchedSwitch H T x y u v d ↔
    (u+d ≤ x ∧ v+d ≤ y) ∧ u/v < x/y ∧ x/y < (u+d)/(v+d) := by
  have hl : ∀ i, 0 < (![x,y] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨hx,hy⟩
  have hg : StrictMonoOn (stockB H x y u v d) (Set.Icc 0 1) := inventory_strict hH hl _
  have signs {a b : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
      (eq : stockA H x y u v d a = stockB H x y u v d b) :
      (T a < T b ↔ delta x y u v d b < 0) ∧ (T b < T a ↔ 0 < delta x y u v d b) := by
    have h := readout_iff (u := u) (v := v) hH hT hx hy hd
      (Set.Ioo_subset_Icc_self ha) (Set.Ioo_subset_Icc_self hb) eq
    constructor
    · simpa only [neg_one_mul, neg_pos, sub_neg] using h (-1)
    · simpa only [one_mul, sub_pos] using h 1
  rw [← unit_window hx hy hu huv hd]
  constructor
  · rintro ⟨a0,b0,a,l,b,h,ha,hL,hb,hU,e₁,e₂,ord,p,q⟩
    have lt := (hg.lt_iff_lt (Set.Ioo_subset_Icc_self hL) (Set.Ioo_subset_Icc_self hU)).mp ord
    exact ⟨(common_start_iff H hx hy hd).mp ⟨a0,b0⟩,l,h,hL,hU,lt,
      (signs ha hL e₁).1.mp p,(signs hb hU e₂).2.mp q⟩
  · rintro ⟨fit,l,h,hL,hU,lt,p,q⟩
    obtain ⟨a0,b0⟩ := (common_start_iff H hx hy hd).mpr fit
    obtain ⟨a,ha,e₁⟩ := interior_match hx hy hu (hu.trans huv) hd fit hH hc hL
    obtain ⟨b,hb,e₂⟩ := interior_match hx hy hu (hu.trans huv) hd fit hH hc hU
    exact ⟨a0,b0,a,l,b,h,ha,hL,hb,hU,e₁,e₂,
      hg (Set.Ioo_subset_Icc_self hL) (Set.Ioo_subset_Icc_self hU) lt,
      (signs ha hL e₁).1.mpr p, (signs hb hU e₂).2.mpr q⟩

end TubeUniverse.TwoWall

/-! ## 15. Two distinct length sweeps at the same fixed amounts -/

namespace TubeUniverse.TwoWall

/-- Extra rational brackets for the capacity cutoffs and the upper end
of the y sweep. They are not rounded replacements for exact endpoints. -/
theorem control_caps :
    (65884572:ℝ)/100000000 < baseRight+transfer ∧
    baseRight+transfer < (65884573:ℝ)/100000000 ∧
    (79282032:ℝ)/100000000 < baseLeft+transfer ∧
    baseLeft+transfer < (79282033:ℝ)/100000000 ∧
    (283012701:ℝ)/100000000 < baseLeft/baseRight ∧
    baseLeft/baseRight < (283012702:ℝ)/100000000 := by
  obtain ⟨lo,hi⟩ := r0_bounds
  have hu := control_inputs.1
  rw [lt_div_iff₀ hu, div_lt_iff₀ hu]
  unfold baseLeft baseRight transfer
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [lo,hi]

/-- Fixed y = 1. The capacity endpoint is included, the dominance
endpoint excluded. -/
theorem control_y_one {x : ℝ} (hx : 0 < x) :
    UnitSwitch x 1 baseRight baseLeft transfer ↔
      baseRight+transfer ≤ x ∧ x < (baseRight+transfer)/(baseLeft+transfer) := by
  obtain ⟨hu,hv,hd⟩ := control_inputs
  obtain ⟨cap,_,_,room,_,_⟩ := control_caps
  have b := control_certificates.2.2.2.2.2
  rw [unit_window hx one_pos hu hv hd, div_one]
  constructor
  · exact fun h => ⟨h.1.1,h.2.2⟩
  · rintro ⟨a,c⟩
    exact ⟨⟨a,by linarith only [room]⟩,by linarith only [cap,b,a],c⟩

/-- Fixed x = 1. The entire open algebraic interval is feasible here,
written in terms of y so the two endpoint ratios are reciprocal. -/
theorem control_x_one {y : ℝ} (hy : 0 < y) :
    UnitSwitch 1 y baseRight baseLeft transfer ↔
      (baseLeft+transfer)/(baseRight+transfer) < y ∧ y < baseLeft/baseRight := by
  obtain ⟨hu,huv,hd⟩ := control_inputs
  have hv := hu.trans huv
  obtain ⟨_,right,_,left,_,_⟩ := control_caps
  have low := control_certificates.2.2.1
  rw [unit_window one_pos hy hu huv hd]
  have lowcond : baseRight/baseLeft < 1/y ↔ y < baseLeft/baseRight := by
    rw [div_lt_div_iff₀ hv hy,lt_div_iff₀ hu,one_mul,mul_comm baseRight y]
  have hicond : 1/y < (baseRight+transfer)/(baseLeft+transfer) ↔
      (baseLeft+transfer)/(baseRight+transfer) < y := by
    rw [div_lt_div_iff₀ hy (add_pos hv hd),div_lt_iff₀ (add_pos hu hd),one_mul,
      mul_comm (baseRight+transfer) y]
  rw [lowcond,hicond]
  constructor
  · exact fun h => ⟨h.2.2,h.2.1⟩
  · rintro ⟨a,b⟩
    exact ⟨⟨by linarith only [right],by linarith only [a,left,low]⟩,b,a⟩

/-- The original mixed pair is feasible and switches. The equal pair fits.
The third conjunct checks the pure-swap minima in the archived units. -/
theorem archived_setups :
    UnitSwitch r0 1 baseRight baseLeft transfer ∧ Fits 1 1 baseRight baseLeft transfer ∧
    (0 < Real.sqrt 3/4 - 2*r0/5 ∧ Real.sqrt 3/4 + 2*r0/5 < 1) := by
  obtain ⟨a,b⟩ := r0_bounds
  obtain ⟨_,h,_,g,_,_⟩ := control_caps
  have c := control_certificates.1
  have hr : 0 < r0 := by linarith only [a]
  have e : Real.sqrt 3 = r0+1 := by unfold r0; ring
  rw [control_y_one hr, fits_iff one_pos one_pos, e]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith only [a,b,c,h,g]

/-- The very same ratio 1/2 is inadmissible at one scale and supports
a reversal at another. -/
theorem same_ratio :
    ¬ Fits (1/2) 1 baseRight baseLeft transfer ∧
    UnitSwitch 1 2 baseRight baseLeft transfer := by
  obtain ⟨a,_,_,_,b,_⟩ := control_caps
  have c := control_certificates.2.2.2.1
  rw [fits_iff (by norm_num : (0:ℝ) < 1/2) one_pos, control_x_one (by norm_num)]
  exact ⟨fun h => by linarith only [a,h.1],by linarith only [c],by linarith only [b]⟩

end TubeUniverse.TwoWall

/-! ## 16. The exact maximum for one fixed three-wall geometry -/

namespace TubeUniverse.Fixed112

private theorem triple_last (a b c : ℝ) : (![a,b,c] : Fin 3 → ℝ) 2 = c := rfl

/-- No ordering on [1,1,2] can give a proper slope outside {1,2,3}. -/
theorem possible (α : Fin 3 → ℝ) :
    properSlopes ![1,1,2] α ⊆ ({1,2,3} : Finset ℝ) := by
  intro s h
  obtain ⟨hi,hn⟩ := mem_sdiff.mp h
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  rw [sum_filter, Fin.sum_univ_three] at hn ⊢
  rw [Fin.sum_univ_three] at hn
  split_ifs at hn ⊢ <;> norm_num [triple_last] at hn ⊢

theorem at_most_two {α β : Fin 3 → ℝ} {m : ℕ} {z : Fin m → ℝ}
    (he : ∑ i, (![1,1,2] : Fin 3 → ℝ) i * α i = ∑ i, (![1,1,2] : Fin 3 → ℝ) i * β i)
    (hz : AlternatingLeads ![1,1,2] α β z) : m - 1 ≤ 2 := by
  have hL : ∀ i, 0 < (![1,1,2] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  have h := (alternating_leads_le_properSlopes _ _ _ hL he z hz).trans
    (card_le_card (union_subset (possible α) (possible β)))
  have h3 : ({1,2,3} : Finset ℝ).card ≤ 3 := by norm_num
  omega

/-- At 2/8, 4/8, 6/8 the differences in inventory are −1/8, 1/8, −1/8.
All three walls change. The matched version follows by the general transfer. -/
theorem two_attained : Attains ![1,1,2] 3 := by
  refine ⟨![2/8,2/8,6/8],![1/8,7/8,4/8],![2/8,4/8,6/8],?_,?_,?_,?_, -1,Or.inr rfl,?_⟩
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_three,triple_last]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij ⊢
  · intro i
    fin_cases i <;> norm_num [excess,Fin.sum_univ_three,max_def,triple_last]

theorem matched_two {H T : ℝ → ℝ}
    (hH : StrictMonoOn H (Set.Icc 0 1)) (hc : ContinuousOn H (Set.Icc 0 1))
    (hT : StrictAntiOn T (Set.Icc 0 1)) :
    MatchedAttains H T ![1,1,2] 3 := by
  apply two_attained.toMatched _ hH hc hT
  intro i
  fin_cases i <;> norm_num

/-- The counterexample also constrains any monotone sequence of matched observations. -/
theorem matched_at_most_two {H T : ℝ → ℝ} {I : Set ℝ} {α β : Fin 3 → ℝ}
    (hH : StrictMonoOn H I) (hT : StrictAntiOn T I)
    (he : ∑ i, (![1,1,2] : Fin 3 → ℝ) i * α i = ∑ i, (![1,1,2] : Fin 3 → ℝ) i * β i)
    {m : ℕ} {M x y : Fin m → ℝ} (hx : ∀ j, x j ∈ I) (hy : ∀ j, y j ∈ I)
    (ha : ∀ j, inventory H ![1,1,2] α (x j) = M j)
    (hb : ∀ j, inventory H ![1,1,2] β (y j) = M j)
    (order : StrictMono M ∨ StrictAnti M)
    (hobs : Alternates (fun j => T (x j) - T (y j))) : m - 1 ≤ 2 := by
  have hL : ∀ i, 0 < (![1,1,2] : Fin 3 → ℝ) i := by
    intro i
    fin_cases i <;> norm_num
  obtain ⟨_,hz⟩ := matched_leads hH hT hL he hx hy ha hb order hobs
  exact at_most_two he hz

end TubeUniverse.Fixed112

/-! ## 17. Full withdrawal intervals for the December controls

Claude's supplied mixed_headline is checked separately, unchanged. Here we
restrict the readout to the unit interval and eliminate both remaining
density inequalities in favor of withdrawal. -/

namespace TubeUniverse.TwoWall

noncomputable def probe (ρ z : ℝ) := 1 + 4/9 - (ρ*z)^2/2
noncomputable def eqBack (w z : ℝ) := (r0+2+w)*z
noncomputable def mixedStop (w : ℝ) :=
  1 - (baseRight+baseLeft+transfer+(3+w)/10)/capacity w
noncomputable def equalStart : ℝ := 1 - (baseLeft+transfer)
noncomputable def equalStop (w : ℝ) :=
  1 - (baseRight+baseLeft+transfer+(r0+2+w)*baseRight)/capacity w

theorem probe_decreases {ρ : ℝ} (hp : 0 < ρ) :
    StrictAntiOn (probe ρ) (Set.Icc 0 1) := by
  intro a ha b _ hab
  have p := mul_lt_mul_of_pos_left hab hp
  have q := mul_nonneg hp.le ha.1
  have h := mul_le_mul_of_nonneg_left p.le q
  have j := mul_lt_mul_of_pos_right p (q.trans_lt p)
  unfold probe
  nlinarith only [h,j]

private theorem times {G : ℝ → ℝ} {z a S f t : ℝ} (hg : StrictMono G)
    (hs : 0 < S) (hm : G z = (1-f)*S) (he : G a = (1-t)*S) :
    (z < a ↔ t < f) ∧ (a < z ↔ f < t) := by
  rw [← hg.lt_iff_lt (a := z) (b := a), ← hg.lt_iff_lt (a := a) (b := z),
    hm, he, mul_lt_mul_iff_of_pos_right hs, mul_lt_mul_iff_of_pos_right hs]
  constructor <;> constructor <;> intro h <;> linarith only [h]

private theorem posR : 0 < r0 := by linarith [r0_bounds.1]

/-- Strict order at every matched supply, expressed entirely in withdrawal
coordinates. At the endpoints and outside the two open leads the pulls tie. -/
theorem mixed_intervals {T : ℝ → ℝ} {w f a b : ℝ} (hw : 0 ≤ w)
    (hT : StrictAntiOn T (Set.Icc 0 1)) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hA : stockA (background w) r0 1 baseRight baseLeft transfer a = (1-f)*capacity w)
    (hB : stockB (background w) r0 1 baseRight baseLeft transfer b = (1-f)*capacity w) :
    (T b < T a ↔ 1/10 < f ∧ f < switchFraction w) ∧
    (T a < T b ↔ switchFraction w < f ∧ f < mixedStop w) := by
  have hH : StrictMono (background w) := fun _ _ h =>
    mul_lt_mul_of_pos_left h (by linarith)
  have hL : ∀ i, 0 < (![r0,1] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨posR,one_pos⟩
  have r := readout_iff (u := baseRight) (v := baseLeft) (hH.strictMonoOn _) hT
    posR one_pos control_inputs.2.2 ha hb (hA.trans hB.symm)
  have rA := r 1
  have rB := r (-1)
  rw [one_mul,one_mul,sub_pos,(mixed_control b).2] at rA
  rw [neg_one_mul,neg_one_mul,neg_pos,neg_pos,sub_neg,(mixed_control b).1] at rB
  let G := inventory (background w) ![r0,1] ![baseRight/r0,baseLeft+transfer]
  have hg : StrictMono G :=
    strictMonoOn_univ.mp (inventory_strict (hH.strictMonoOn _) hL _)
  have hm : G b = (1-f)*capacity w := by
    simpa only [stockB,div_one,G] using hB
  have hc : 0 < capacity w := by unfold capacity; linarith [posR]
  have u : baseRight/r0 = 1/10 := by
    rw [div_eq_iff posR.ne']
    unfold baseRight
    ring
  obtain ⟨_,_,l,h,_,_⟩ := control_caps
  have first : G (9/10) = (1-1/10)*capacity w := by
    simp only [G,inventory,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,u,
      max_eq_left (by norm_num : (1:ℝ)/10 ≤ 9/10),
      max_eq_left (show baseLeft+transfer ≤ 9/10 by linarith)]
    unfold background capacity
    ring
  have last : G (1/10) = (1-mixedStop w)*capacity w := by
    simp only [G,inventory,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,u,max_self,
      max_eq_right (show 1/10 ≤ baseLeft+transfer by linarith),mixedStop,sub_sub_cancel,
      div_mul_cancel₀ _ hc.ne']
    unfold background baseRight
    ring
  obtain ⟨m1,m2⟩ := mixed_withdrawal hw hm
  rw [rA,rB,m1,m2,(times hg hc hm first).1,(times hg hc hm last).2]
  exact ⟨and_comm,and_comm⟩

/-- One statement for the actual normalized quadratic probe in the mixed case. -/
theorem mixed_probe {ρ w f a b : ℝ} (hp : 0 < ρ) (hw : 0 ≤ w)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hA : stockA (background w) r0 1 baseRight baseLeft transfer a = (1-f)*capacity w)
    (hB : stockB (background w) r0 1 baseRight baseLeft transfer b = (1-f)*capacity w) :
    (probe ρ b < probe ρ a ↔ 1/10 < f ∧ f < switchFraction w) ∧
    (probe ρ a < probe ρ b ↔ switchFraction w < f ∧ f < mixedStop w) :=
  mixed_intervals hw (probe_decreases hp) ha hb hA hB

end TubeUniverse.TwoWall

namespace TubeUniverse.TwoWall

theorem equal_lead_iff (z : ℝ) :
    delta 1 1 baseRight baseLeft transfer z < 0 ↔
    baseRight < z ∧ z < baseLeft + transfer := by
  obtain ⟨_,hu,hd⟩ := control_inputs
  unfold delta
  rw [sub_neg, clip_lt hd, one_mul]
  constructor
  · rintro ⟨p,q,_⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨p,q⟩
    exact ⟨by linarith,by linarith,by linarith⟩

/-- The equal-wall case includes the original short wall in its shared background. -/
theorem equal_intervals {T : ℝ → ℝ} {w f a b : ℝ} (hw : 0 ≤ w)
    (hT : StrictAntiOn T (Set.Icc 0 1)) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hA : stockA (eqBack w) 1 1 baseRight baseLeft transfer a = (1-f)*capacity w)
    (hB : stockB (eqBack w) 1 1 baseRight baseLeft transfer b = (1-f)*capacity w) :
    T a ≤ T b ∧ (T a < T b ↔ equalStart < f ∧ f < equalStop w) := by
  have hH : StrictMono (eqBack w) := fun _ _ h =>
    mul_lt_mul_of_pos_left h (by linarith [posR])
  have hL : ∀ i, 0 < (![1,1] : Fin 2 → ℝ) i := Fin.forall_fin_two.mpr ⟨one_pos,one_pos⟩
  have r := readout_iff (u := baseRight) (v := baseLeft) (hH.strictMonoOn _) hT
    one_pos one_pos control_inputs.2.2 ha hb (hA.trans hB.symm)
  have rA := r 1
  have rB := r (-1)
  rw [one_mul,one_mul,sub_pos] at rA
  rw [neg_one_mul,neg_one_mul,neg_pos,neg_pos,sub_neg,equal_lead_iff] at rB
  refine ⟨le_of_not_gt (fun h => (not_lt.mpr (equal_control b)) (rA.mp h)),?_⟩
  let G := inventory (eqBack w) ![1,1] ![baseRight,baseLeft+transfer]
  have hg : StrictMono G := strictMonoOn_univ.mp (inventory_strict (hH.strictMonoOn _) hL _)
  have hm : G b = (1-f)*capacity w := by simpa only [stockB,div_one,G] using hB
  have hc : 0 < capacity w := by unfold capacity; linarith [posR]
  obtain ⟨_,hu,hd⟩ := control_inputs
  have h : baseRight ≤ baseLeft+transfer := by linarith
  have first : G (baseLeft+transfer) = (1-equalStart)*capacity w := by
    simp only [G,inventory,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,max_self,
      max_eq_left h,equalStart,sub_sub_cancel]
    unfold eqBack capacity
    ring
  have last : G baseRight = (1-equalStop w)*capacity w := by
    simp only [G,inventory,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,max_self,
      max_eq_right h,equalStop,sub_sub_cancel,div_mul_cancel₀ _ hc.ne']
    unfold eqBack
    ring
  rw [rB,(times hg hc hm first).1,(times hg hc hm last).2]
  exact and_comm

theorem equal_probe {ρ w f a b : ℝ} (hp : 0 < ρ) (hw : 0 ≤ w)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hA : stockA (eqBack w) 1 1 baseRight baseLeft transfer a = (1-f)*capacity w)
    (hB : stockB (eqBack w) 1 1 baseRight baseLeft transfer b = (1-f)*capacity w) :
    probe ρ a ≤ probe ρ b ∧ (probe ρ a < probe ρ b ↔ equalStart < f ∧ f < equalStop w) :=
  equal_intervals hw (probe_decreases hp) ha hb hA hB

/-- In the plotted run w = √3/2. Strict rational enclosures of every
nontrivial time on the withdrawal axis, including all ends of strict leads. -/
theorem all_endpoints :
    let w := Real.sqrt 3/2
    ((44769268:ℝ)/100000000 < switchFraction w ∧
      switchFraction w < (44769269:ℝ)/100000000) ∧
    (77623956:ℝ)/100000000 < mixedStop w ∧
    mixedStop w < (77623957:ℝ)/100000000 ∧
    (20717967:ℝ)/100000000 < equalStart ∧
    equalStart < (20717968:ℝ)/100000000 ∧
    (79824803:ℝ)/100000000 < equalStop w ∧
    equalStop w < (79824804:ℝ)/100000000 := by
  refine ⟨withdrawal_certificate,?_⟩
  obtain ⟨l,h⟩ := r0_bounds
  have e : Real.sqrt 3/2 = (r0+1)/2 := by unfold r0; ring
  have sq : r0*r0 = 2-2*r0 := by
    unfold r0
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have hc : 0 < capacity ((r0+1)/2) := by unfold capacity; linarith
  rw [e, mixedStop, equalStop, lt_sub_comm, sub_lt_comm, div_lt_iff₀ hc, lt_div_iff₀ hc]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals try rw [lt_sub_comm,div_lt_iff₀ hc]
  all_goals try rw [sub_lt_comm,lt_div_iff₀ hc]
  all_goals simp only [equalStart,baseRight,baseLeft,transfer,capacity]
  all_goals linarith only [l,h,sq]

end TubeUniverse.TwoWall

/-! ## 18. Counting changed sites after putting unchanged sites in the background -/

namespace TubeUniverse

variable {k n m : ℕ}

/-- List changed sites first. The same second block in both preparations
can be absorbed exactly into the background. -/
theorem absorb_unchanged (H : ℝ → ℝ) (L α : Fin k → ℝ) (K γ : Fin n → ℝ) :
    inventory H (Fin.append L K) (Fin.append α γ) = inventory (inventory H K γ) L α := by
  funext z
  simp only [inventory, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  ring

theorem binding_reduction (L α β : Fin k → ℝ) (K γ : Fin n → ℝ) :
    (∑ i, Fin.append L K i * Fin.append α γ i = ∑ i, Fin.append L K i * Fin.append β γ i) ↔
      ∑ i, L i * α i = ∑ i, L i * β i := by
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, add_left_inj]

/-- A five-site system with at least one unchanged site has at most four
changed sites. Here the two blocks are supplied explicitly. -/
theorem passive_five_bound {H T : ℝ → ℝ} {I : Set ℝ}
    {L α β : Fin k → ℝ} {K γ : Fin n → ℝ}
    (htotal : k+n = 5) (hp : 1 ≤ n) (hk : 2 ≤ k)
    (hH : StrictMonoOn H I) (hT : StrictAntiOn T I)
    (hL : ∀ i, 0 < L i) (hK : ∀ i, 0 < K i)
    (he : ∑ i, Fin.append L K i * Fin.append α γ i = ∑ i, Fin.append L K i * Fin.append β γ i)
    {M x y : Fin m → ℝ} (hx : ∀ j, x j ∈ I) (hy : ∀ j, y j ∈ I)
    (ha : ∀ j, inventory H (Fin.append L K) (Fin.append α γ) (x j) = M j)
    (hb : ∀ j, inventory H (Fin.append L K) (Fin.append β γ) (y j) = M j)
    (order : StrictMono M ∨ StrictAnti M)
    (hobs : Alternates (fun j => T (x j) - T (y j))) :
    k ≤ 4 ∧ m-1 ≤ 5 ∧ ((∃ c, ∀ i, L i = c) → m-1 ≤ k-2) := by
  rw [absorb_unchanged] at ha hb
  have h := matched_reversal_bounds hk (inventory_strict hH hK γ) hT hL
    ((binding_reduction L α β K γ).mp he) hx hy ha hb order hobs
  exact ⟨by omega,by omega,h.2.2⟩

end TubeUniverse

/-! ## 19. Alternating strict leads under conjugacy, without smoothness

A contact with the leading graph gives an opposite strict lead on the dual
axis. Contacts for consecutive opposite leads must be strictly ordered.
This argument does not differentiate either function. -/

namespace TubeUniverse.Dual

structure Pair (I J : Set ℝ) (F U : ℝ → ℝ) : Prop where
  bound : ∀ x ∈ I, ∀ p ∈ J, x*p ≤ F x + U p
  left : ∀ x ∈ I, ∃ p ∈ J, F x + U p = x*p
  right : ∀ p ∈ J, ∃ x ∈ I, F x + U p = x*p

variable {I J : Set ℝ} {F G U V : ℝ → ℝ}

theorem Pair.flip (h : Pair I J F U) : Pair J I U F := by
  refine ⟨fun p hp x hx => ?_,fun p hp => ?_,fun x hx => ?_⟩
  · simpa only [mul_comm p x,add_comm (U p)] using h.bound x hx p hp
  · obtain ⟨x,hx,e⟩ := h.right p hp
    exact ⟨x,hx,by linarith only [e]⟩
  · obtain ⟨p,hp,e⟩ := h.left x hx
    exact ⟨p,hp,by linarith only [e]⟩

/-- m increasing sample locations, with prescribed orientation s at the first. -/
def Pattern (I : Set ℝ) (F G : ℝ → ℝ) (m : ℕ) (s : ℝ) : Prop :=
  ∃ z : Fin m → ℝ, StrictMono z ∧ ∀ i, z i ∈ I ∧
    0 < s * (-1:ℝ)^i.val * (F (z i) - G (z i))

private theorem contact_order (a : Pair I J F U) (b : Pair I J G V)
    {x y p q : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hp : p ∈ J) (hq : q ∈ J)
    (h : x < y) (f : G x < F x) (g : F y < G y)
    (u : F x + U p = x*p) (v : G y + V q = y*q) : p < q := by
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr h.le)
  linarith only [a.bound y hy p hp,b.bound x hx q hq,f,g,u,v]

theorem transfer (a : Pair I J F U) (b : Pair I J G V) {m : ℕ} {s : ℝ}
    (hs : Pattern I F G m s) : Pattern J U V m (-s) := by
  obtain ⟨z,hz,ht⟩ := hs
  choose p hp ep using fun i => a.left (z i) (ht i).1
  choose q hq eq using fun i => b.left (z i) (ht i).1
  let r (i : Fin m) := if G (z i) < F (z i) then p i else q i
  refine ⟨r,?_,?_⟩
  · cases m with
    | zero => exact fun i => Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have f := (ht i.castSucc).2
      have g := (ht i.succ).2
      rw [Fin.coe_castSucc] at f
      rw [Fin.val_succ,pow_succ,← mul_assoc,mul_neg_one,neg_mul,neg_pos] at g
      have low := (ht i.castSucc).1
      have high := (ht i.succ).1
      have ord := hz (Fin.castSucc_lt_succ i)
      rcases mul_pos_iff.mp f with ⟨f₁,f₂⟩ | ⟨f₁,f₂⟩ <;>
        rcases mul_neg_iff.mp g with ⟨g₁,g₂⟩ | ⟨g₁,g₂⟩
      · have h := sub_pos.mp f₂
        have j := sub_neg.mp g₂
        simp only [r,if_pos h,if_neg j.asymm]
        exact contact_order a b low high (hp _) (hq _) ord h j (ep _) (eq _)
      · exact (f₁.asymm g₁).elim
      · exact (f₁.asymm g₁).elim
      · have h := sub_neg.mp f₂
        have j := sub_pos.mp g₂
        simp only [r,if_neg h.asymm,if_pos j]
        exact contact_order b a low high (hq _) (hp _) ord h j (eq _) (ep _)
  · intro i
    have hx := (ht i).1
    rw [neg_mul]
    rcases mul_pos_iff.mp (ht i).2 with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simp only [r,if_pos (sub_pos.mp hb)]
      exact ⟨hp i, mul_pos_of_neg_of_neg (neg_neg_of_pos ha)
        (by linarith only [hb,ep i,b.bound _ hx _ (hp i)])⟩
    · simp only [r,if_neg (sub_neg.mp hb).asymm]
      exact ⟨hq i,mul_pos (neg_pos.mpr ha)
        (by linarith only [hb,eq i,a.bound _ hx _ (hq i)])⟩

theorem pattern_iff (a : Pair I J F U) (b : Pair I J G V) (m : ℕ) (s : ℝ) :
    Pattern I F G m s ↔ Pattern J U V m (-s) := by
  refine ⟨transfer a b, fun h => ?_⟩
  simpa only [neg_neg] using transfer a.flip b.flip h

end TubeUniverse.Dual

/-! ## 20. The finite cumulative-length curve

At length p, take the lowest minimum densities first, using a fraction
of the group at the last threshold if necessary. prefix_formula proves
this expression for the conjugate. No differentiability or tie-breaking
assumption is used. -/

namespace TubeUniverse.Dual

variable {k : ℕ} {L α β : Fin k → ℝ}

noncomputable def through (L α : Fin k → ℝ) (z : ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => α i ≤ z), L i

noncomputable def cost (L α : Fin k → ℝ) (p : ℝ) : ℝ :=
  sSup (Set.range fun z => z*p - excess L α z)

private theorem closed_line (hL : ∀ i, 0 < L i) (α : Fin k → ℝ) (z x : ℝ) :
    excess L α z + through L α z * (x-z) ≤ excess L α x := by
  unfold excess through
  rw [sum_mul,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : α i ≤ z
  · rw [if_pos h,max_eq_left (sub_nonneg.mpr h),← mul_add,sub_add_sub_cancel']
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hL i).le
  · rw [if_neg h,max_eq_right (sub_nonpos.mpr (lt_of_not_ge h).le),mul_zero,add_zero]
    exact mul_nonneg (hL i).le (le_max_right _ _)

/-- Find an atom containing length coordinate p, with the entire tie group available. -/
theorem pivot (hk : 0 < k) (α : Fin k → ℝ) {p : ℝ}
    (hp : p ∈ Set.Icc 0 (∑ i, L i)) :
    ∃ i, activeSlope L α (α i) ≤ p ∧ p ≤ through L α (α i) := by
  let eligible := univ.filter fun i => p ≤ through L α (α i)
  obtain ⟨j,hj,top⟩ := univ.exists_max_image α ⟨⟨0,hk⟩,mem_univ _⟩
  have hj' : j ∈ eligible := by
    refine mem_filter.mpr ⟨hj,?_⟩
    rw [through,filter_eq_self.mpr top]
    exact hp.2
  obtain ⟨i,hi,low⟩ := eligible.exists_min_image α ⟨j,hj'⟩
  refine ⟨i,?_,(mem_filter.mp hi).2⟩
  let S := univ.filter fun t => α t < α i
  change ∑ t ∈ S, L t ≤ p
  by_cases e : S.Nonempty
  · obtain ⟨j,hj,hmax⟩ := S.exists_max_image α e
    have before := (mem_filter.mp hj).2
    have eq : univ.filter (fun t => α t ≤ α j) = S := by
      ext t
      exact ⟨fun ht => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp ht).2).trans_lt before⟩,
        fun ht => mem_filter.mpr ⟨mem_univ _,hmax t ht⟩⟩
    by_contra! bad
    have he : p ≤ through L α (α j) := by rw [through,eq]; exact bad.le
    exact (not_le_of_gt before) (low j (mem_filter.mpr ⟨mem_univ _,he⟩))
  · rw [not_nonempty_iff_eq_empty.mp e,sum_empty]
    exact hp.1

private theorem contact (hL : ∀ i, 0 < L i) {t p : ℝ}
    (lo : activeSlope L α t ≤ p) (hi : p ≤ through L α t) :
    cost L α p = t*p - excess L α t ∧ ∀ z, z*p - excess L α z ≤ t*p - excess L α t := by
  have h (z : ℝ) : z*p - excess L α z ≤ t*p - excess L α t := by
    rcases le_total z t with hz | hz
    · linarith only [supporting_line hL α t z,
        mul_le_mul_of_nonpos_right lo (sub_nonpos.mpr hz)]
    · linarith only [closed_line hL α t z,
        mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hz)]
  have g : IsGreatest (Set.range (fun z => z*p - excess L α z)) (t*p - excess L α t) :=
    ⟨⟨t,rfl⟩,by rintro _ ⟨z,rfl⟩; exact h z⟩
  exact ⟨g.csSup_eq,h⟩

/-- Exact cumulative cost. All sites strictly below t are taken in full.
The residual length is charged at t regardless of ties. -/
theorem prefix_formula (hL : ∀ i, 0 < L i) {t p : ℝ}
    (lo : activeSlope L α t ≤ p) (hi : p ≤ through L α t) :
    cost L α p =
      (∑ i ∈ univ.filter (fun i => α i < t), L i * α i) + (p-activeSlope L α t)*t := by
  have e : excess L α t =
      activeSlope L α t * t - ∑ i ∈ univ.filter (fun i => α i < t), L i * α i := by
    unfold activeSlope excess
    rw [sum_mul,← sum_sub_distrib,sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : α i < t
    · rw [if_pos h,max_eq_left (sub_nonneg.mpr h.le),mul_sub]
    · rw [if_neg h,max_eq_right (sub_nonpos.mpr (not_lt.mp h)),mul_zero]
  rw [(contact hL lo hi).1,e]
  ring

theorem discrete_pair (hk : 0 < k) (hL : ∀ i, 0 < L i)
    (ha : ∀ i, α i ∈ Set.Icc (0:ℝ) 1) :
    Pair (Set.Icc 0 1) (Set.Icc 0 (∑ i, L i)) (excess L α) (cost L α) := by
  constructor
  · intro z _ p hp
    obtain ⟨i,l,h⟩ := pivot hk α hp
    have e := contact hL l h
    linarith only [e.1,e.2 z]
  · intro z _
    have a : 0 ≤ activeSlope L α z := sum_nonneg fun i _ => (hL i).le
    have b : activeSlope L α z ≤ ∑ i, L i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => (hL i).le)
    have c : activeSlope L α z ≤ through L α z := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (hL i).le)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.le⟩
    exact ⟨_,⟨a,b⟩,by linarith only [(contact hL le_rfl c).1]⟩
  · intro p hp
    obtain ⟨i,l,h⟩ := pivot hk α hp
    exact ⟨α i,ha i,by linarith only [(contact hL l h).1]⟩

/-- Every finite alternating strict pattern exists on one axis exactly
when the opposite orientation of the same length exists on the other.
Ties do not contribute to the count. Equal means are unnecessary here. -/
theorem finite_crossing_equivalence (hk : 0 < k) (hL : ∀ i, 0 < L i)
    (ha : ∀ i, α i ∈ Set.Icc (0:ℝ) 1) (hb : ∀ i, β i ∈ Set.Icc (0:ℝ) 1)
    (m : ℕ) (s : ℝ) :
    Pattern (Set.Icc 0 1) (excess L α) (excess L β) m s ↔
    Pattern (Set.Icc 0 (∑ i, L i)) (cost L α) (cost L β) m (-s) :=
  pattern_iff (discrete_pair hk hL ha) (discrete_pair hk hL hb) m s

end TubeUniverse.Dual

/-! ## 21. One shorter wall of any relative length and n unit walls

Let r be the ratio of the short to long lengths. A family of examples
attains the general ceiling for every 0 < r < 1. The original normalized
geometry r = √3 − 1 is included. The minima vary in this construction. -/

namespace TubeUniverse.OneShort

variable {r : ℝ}
noncomputable def lengths (r : ℝ) (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) r (fun _ => 1)
noncomputable def high (r : ℝ) (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) (2*(n:ℝ)+1) (fun i => 2*(i.val:ℝ)+2-r)
noncomputable def low (r : ℝ) (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.cons (α := fun _ => ℝ) 1 (fun i => 2*(i.val:ℝ)+2+r)
noncomputable def sample (r : ℝ) (j : ℕ) :=
  if Even j then (j:ℝ)+2-r else (j:ℝ)+1+r

theorem balanced (r : ℝ) (n : ℕ) :
    ∑ i, lengths r n i * high r n i = ∑ i, lengths r n i * low r n i := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib,Fin.sum_univ_succ]
  simp only [lengths,high,low,Fin.cons_zero,Fin.cons_succ,one_mul]
  have e (i : Fin n) : 2*(i.val:ℝ)+2-r-(2*(i.val:ℝ)+2+r) = -(2*r) := by ring
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

private theorem long_part (hr : 0 < r) {n q : ℕ} (hq : q ≤ n) {z : ℝ}
    (l : 2*(q:ℝ)+r ≤ z) (h : z ≤ 2*(q:ℝ)+2-r) :
    (∑ i : Fin n, max (z-(2*(i.val:ℝ)+2-r)) 0) -
    (∑ i : Fin n, max (z-(2*(i.val:ℝ)+2+r)) 0) = (q:ℝ)*(2*r) := by
  let f (i : ℕ) := max (z-(2*(i:ℝ)+2-r)) 0 - max (z-(2*(i:ℝ)+2+r)) 0
  have front (i : ℕ) (a : i < q) : f i = 2*r := by
    have := rstep a
    unfold f
    rw [max_eq_left (by linarith),max_eq_left (by linarith)]
    ring
  have back (i : ℕ) (a : q ≤ i) (_ : i < n) : f i = 0 := by
    have : (q:ℝ) ≤ i := Nat.cast_le.mpr a
    unfold f
    rw [max_eq_right (by linarith),max_eq_right (by linarith),sub_zero]
  rw [← sum_sub_distrib]
  change ∑ i : Fin n, f i.val = _
  rw [prefix_sum hq f (fun _ => 2*r) front back,sum_const,card_range,nsmul_eq_mul]

private theorem sample_loc (hr : 0 < r) (hr' : r < 1) (j : ℕ) :
    (j:ℝ)+1 < sample r j ∧ sample r j < (j:ℝ)+2 := by
  unfold sample
  split <;> constructor <;> linarith

theorem gap (hr : 0 < r) (hr' : r < 1) {n j : ℕ} (hj : j < 2*n) :
    excess (lengths r n) (high r n) (sample r j) -
    excess (lengths r n) (low r n) (sample r j) = -(-1:ℝ)^j * (r*(1-r)) := by
  obtain ⟨l,h⟩ := sample_loc hr hr' j
  have a := rstep hj
  push_cast at a
  have pos : 0 ≤ sample r j - 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have neg : sample r j - (2*(n:ℝ)+1) ≤ 0 := by linarith
  unfold excess
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [lengths,high,low,Fin.cons_zero,Fin.cons_succ,one_mul]
  rw [max_eq_left pos,max_eq_right neg]
  rcases Nat.even_or_odd j with he | ho
  · rw [he.neg_one_pow]
    have eq : sample r j = (j:ℝ)+2-r := if_pos he
    obtain ⟨p,hp⟩ := he
    rw [show (j:ℝ) = p + (p:ℝ) by rw [hp,Nat.cast_add]] at eq
    have c := long_part hr (n := n) (q := p) (by omega) (z := sample r j)
      (by linarith) (by linarith)
    linarith only [c,congrArg (fun t => r*t) eq]
  · rw [ho.neg_one_pow]
    have eq : sample r j = (j:ℝ)+1+r := if_neg (Nat.not_even_iff_odd.mpr ho)
    obtain ⟨p,hp⟩ := ho
    rw [show (j:ℝ) = 2*(p:ℝ)+1 by rw [hp]; push_cast; rfl] at eq
    have c := long_part hr (n := n) (q := p+1) (by omega) (z := sample r j)
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at c
    linarith only [c,congrArg (fun t => r*t) eq]

theorem sharp (hr : 0 < r) (hr' : r < 1) (n : ℕ) (hn : 0 < n) :
    Attains (lengths r n) (2*n) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  refine box_witness (lengths r n) (high r n) (low r n) (fun j : Fin (2*n) => sample r j)
    (b := 2*(n:ℝ)+2) (by positivity) ?_ ?_ (balanced r n) ?_
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [high,low,Fin.cons_zero,Set.mem_Ioo]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith
    · have := rstep j.isLt
      have h := Nat.cast_nonneg (α := ℝ) j.val
      simp only [high,low,Fin.cons_succ,Set.mem_Ioo]
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩ <;> linarith
  · intro i
    obtain ⟨l,h⟩ := sample_loc hr hr' i.val
    have hn' := rstep i.isLt
    push_cast at hn'
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],by linarith⟩
  · refine ⟨?_, -1,Or.inr rfl,fun j => ?_⟩
    · intro i j h
      have step := rstep (show i.val < j.val from h)
      exact (sample_loc hr hr' i.val).2.trans_le
        (by linarith [(sample_loc hr hr' j.val).1])
    · rw [gap hr hr' j.isLt]
      have pos := mul_pos hr (sub_pos.mpr hr')
      rcases neg_one_pow_eq_or ℝ j.val with e | e <;> rw [e] <;> norm_num <;> exact pos

theorem matched_sharp_for_ratio (hr : 0 < r) (hr' : r < 1) (n : ℕ) (hn : 0 < n)
    {H T : ℝ → ℝ} (hH : StrictMonoOn H (Set.Icc 0 1)) (hc : ContinuousOn H (Set.Icc 0 1))
    (hT : StrictAntiOn T (Set.Icc 0 1)) : MatchedAttains H T (lengths r n) (2*n) := by
  apply (sharp hr hr' n hn).toMatched _ hH hc hT
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [lengths,hr]

theorem five_site_example {H T : ℝ → ℝ}
    (hH : StrictMonoOn H (Set.Icc 0 1)) (hc : ContinuousOn H (Set.Icc 0 1))
    (hT : StrictAntiOn T (Set.Icc 0 1)) :
    MatchedAttains H T (lengths TwoWall.r0 3) 6 :=
  matched_sharp_for_ratio (by linarith [TwoWall.r0_bounds.1])
    (by linarith [TwoWall.r0_bounds.2]) 3 (by decide) hH hc hT

end TubeUniverse.OneShort
