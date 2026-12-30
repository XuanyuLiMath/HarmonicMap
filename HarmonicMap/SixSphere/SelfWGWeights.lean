module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The two weak weights for the remaining adjacent interaction

III.4G.1 of `main.tex`, lines 15959–15985. Use an affine lower bound
for the base weight up to one half and a constant bound thereafter.
The comparison involves no division by the strong energy.
-/

public section

namespace HarmonicMap

/-- The two weights cover the change of denominator, including at zero energy. -/
theorem self_wg_weights (P s : ℝ) (hp : 0 ≤ P) (hs : 0 ≤ s) (h : s ≤ 5.13 * P) :
    let W := 15.375 - 10 / (1 + 5.5 * P)
    5.375 ≤ W ∧ 4 * 7090 * s ≤ 24 * 5.23 * ((W + 10 * s) * (W + 6 * s)) := by
  intro W
  have hw : 5.375 ≤ W := by
    unfold W
    rw [le_sub_comm, div_le_iff₀ (by positivity)]
    linarith only [hp]
  have hd : 10 / (1 + 5.5 * P) ≤ 10 / (1 + s) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [h, hp])
  have lower (w : ℝ) (hw₀ : 0 ≤ w) (hle : w ≤ W) :
      (w + 10 * s) * (w + 6 * s) ≤ (W + 10 * s) * (W + 6 * s) :=
    mul_le_mul (add_le_add_left hle _) (add_le_add_left hle _) (by positivity)
      (by linarith only [hw, hs])
  refine ⟨hw, ?_⟩
  rcases le_total s 0.5 with hsmall | hlarge
  · have hl : 5.375 + 6 * s ≤ W := by
      unfold W
      rw [le_sub_comm]
      refine hd.trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith only [hs, mul_nonneg hs (sub_nonneg.mpr hsmall)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower _ (by positivity) hl) (by norm_num))
    linarith only [hs, sq_nonneg s, sq_nonneg (8 * s - 5.375)]
  · have hl : 8 ≤ W := by
      unfold W
      rw [le_sub_comm]
      refine hd.trans ?_
      rw [div_le_iff₀ (by positivity)]
      linarith only [hlarge]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower _ (by norm_num) hl) (by norm_num))
    linarith only [hs, sq_nonneg s, sq_nonneg (7 * s - 8)]

end HarmonicMap
