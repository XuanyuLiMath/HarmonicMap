module

public import HarmonicMap.Defs.SelfWRFour
import HarmonicMap.SixSphere.SelfWRFourD
import HarmonicMap.SixSphere.SelfWRFourDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rotation costs on the higher weak degrees

III.4E.2, `main.tex` lines 15297–15304. The weak moment budget controls
both diagonal terms and the coupling between the two parities.
-/

public section

namespace HarmonicMap

/-- The rotation and the constant potential cost at most 13 per squared norm. -/
theorem self_wh_rotation (b Y α z : ℝ) (hR : selfWRSixR b Y ≤ 1 - 1.63 * α ^ 2)
    (hl : α ^ 2 ≤ 0.10) (hz : z ^ 2 ≤ 1) :
    let D := selfWRSixD b Y (z ^ 2)
    let C := selfWRFourC b Y (z ^ 2)
    D ≤ 4.25 * selfWRSixR b Y ∧ |α * z * C| ≤ 6.05 ∧
      ∀ a b : ℝ, (D + 2.625) * (a ^ 2 + b ^ 2) - 2 * α * z * C * a * b ≤
        13 * (a ^ 2 + b ^ 2) := by
  intro D C
  have h₀ : 0 ≤ selfWRSixR b Y := by unfold selfWRSixR; positivity
  have hzz := mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hz)
  have hD : D ≤ 4.25 * selfWRSixR b Y := by
    refine (self_wr_four_d b Y _ (sq_nonneg z) hz).trans (mul_le_mul_of_nonneg_right ?_ h₀)
    linarith only [hz, hzz]
  have hC : C ^ 2 ≤ 436 * selfWRSixR b Y := by
    refine (self_wr_four_dual b Y _ (sq_nonneg z) hz).1.trans (mul_le_mul_of_nonneg_right ?_ h₀)
    linarith only [hz, hzz]
  have hα : α ^ 2 * selfWRSixR b Y ≤ 0.0837 := by
    linarith only [mul_le_mul_of_nonneg_left hR (sq_nonneg α), hl, sq_nonneg (0.10 - α ^ 2)]
  have hc : |α * z * C| ≤ 6.05 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs, mul_pow, mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hz (mul_nonneg (sq_nonneg α) (sq_nonneg C)),
      mul_le_mul_of_nonneg_left hC (sq_nonneg α), hα]
  refine ⟨hD, hc, ?_⟩
  intro u v
  have hd : D ≤ 4.25 := by linarith only [hD, hR, sq_nonneg α]
  obtain ⟨hm, hp⟩ := abs_le.mp hc
  linarith only [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (u + v)),
    mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (u - v)),
    mul_le_mul_of_nonneg_right hd (add_nonneg (sq_nonneg u) (sq_nonneg v)),
    sq_nonneg u, sq_nonneg v]

end HarmonicMap
