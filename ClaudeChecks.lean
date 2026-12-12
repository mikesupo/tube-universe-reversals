/- Reviewer's file (Claude, 11 Dec 2026). Not part of the submitted proof.
   One composed statement for the note's headline sentence, built only from
   theorems already in TubeUniverseReversals.lean. -/
import TubeUniverseReversals

namespace TubeUniverse.TwoWall

theorem mixed_headline {T : ℝ → ℝ} {w f zA zB : ℝ} (hw : 0 ≤ w)
    (hT : StrictAntiOn T Set.univ)
    (hA : inventory (background w) ![r0,1] ![(baseRight+transfer)/r0, baseLeft] zA
        = (1-f)*capacity w)
    (hB : inventory (background w) ![r0,1] ![baseRight/r0, baseLeft+transfer] zB
        = (1-f)*capacity w) :
    (T zB < T zA ↔ f < switchFraction w ∧ zB < 9/10) ∧
    (T zA < T zB ↔ switchFraction w < f ∧ 1/10 < zB) := by
  obtain ⟨hu, _, hd⟩ := control_inputs
  have hx : 0 < r0 := by
    unfold baseRight at hu
    linarith
  have hH : StrictMonoOn (background w) Set.univ :=
    fun _ _ _ _ h => mul_lt_mul_of_pos_left h (by linarith)
  have hm : inventory (background w) ![r0,1] ![(baseRight+transfer)/r0, baseLeft/1] zA
      = inventory (background w) ![r0,1] ![baseRight/r0, (baseLeft+transfer)/1] zB := by
    simpa only [div_one] using hA.trans hB.symm
  have ro := fun s : ℝ => readout_iff (x := r0) (y := 1) (u := baseRight) (v := baseLeft)
    (d := transfer) hH hT hx one_pos hd (Set.mem_univ zA) (Set.mem_univ zB) hm s
  obtain ⟨m1, m2⟩ := mixed_withdrawal hw hB
  obtain ⟨c1, c2⟩ := mixed_control zB
  constructor
  · have h1 := ro 1
    rw [one_mul, one_mul, sub_pos] at h1
    rw [h1, c2, m2]
  · have h2 := ro (-1)
    rw [neg_one_mul, neg_one_mul, neg_pos, neg_pos, sub_neg] at h2
    rw [h2, c1, m1]
    exact and_comm

end TubeUniverse.TwoWall

#print axioms TubeUniverse.TwoWall.mixed_headline
