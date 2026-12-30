module

public import HarmonicMap.Defs.SelfAW
import HarmonicMap.SixSphere.SelfXOCoefficients
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Increment of the mixed angular multiplier

III.4E.2, (AW3) in `main.tex`. Subtraction cancels the terms independent
of the rotation eigenvalue. Bound the two parts of the remaining slope
using the weak moment estimate and the weighted height bound.
-/

public section

namespace HarmonicMap

/-- The weighted multiplier changes by at most 2.14 per unit of rotation eigenvalue. -/
theorem self_wh_step (b Y α z t i j : ℝ) (hR : selfWRSixR b Y ≤ 1) (hl : α ^ 2 ≤ 0.10)
    (hz : z ^ 2 ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) (htz : t * |z| ≤ 0.621) :
    let F := fun i => t * (selfAWC i b Y (z ^ 2) - α * z * selfAWU i (z ^ 2))
    |F i| ≤ |F j| + 2.14 * |i - j| := by
  intro F
  let N := (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * (1 - z ^ 2)
  let K := 0.45 * b + 1.5 * (Y / 10)
  let W := -2 * 2.25 * 0.68 * 0.10 / (4 + 0.10 : ℝ)
  have hN : |N| ≤ 1.33 := by
    unfold N
    exact abs_le.mpr ⟨by linarith only [sq_nonneg z], by linarith only [hz]⟩
  have hK : |K| ≤ 0.3975 := by
    have hs : Real.sqrt (selfWRSixR b Y) ≤ 1 := Real.sqrt_le_iff.mpr
      ⟨by norm_num, by simpa using hR⟩
    exact (self_xo_coefficients b Y (z ^ 2) (sq_nonneg z) hz).1.trans
      (mul_le_of_le_one_right (by norm_num) hs)
  have hW : |W| ≤ 0.08 := by norm_num [W]
  have ha : |α| ≤ 0.32 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    linarith only [hl]
  have hs : |t * 4 * N * K + t * z * α * W| ≤ 2.14 := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_of_nonneg ht, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    refine le_trans (b := (1 : ℝ) * 4 * 1.33 * 0.3975 + 0.621 * 0.32 * 0.08) ?_ (by norm_num)
    gcongr
  have he : F i = F j + (t * 4 * N * K + t * z * α * W) * (i - j) := by
    dsimp only [F, selfAWC, selfAWU, N, K, W]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)

end HarmonicMap
