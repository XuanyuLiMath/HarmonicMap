module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reduction to the mean endpoint in row II

III.1.8, `main.tex` lines 6500–6512. Bounding the increment of the
square root directly also covers zero spread.
-/

open scoped Real

public section

namespace HarmonicMap

private theorem second_sqrt_slope {d e : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.75)
    (he : 0.065 ≤ e) :
    √(d * (1 + 6 * e) * e) ≤ √(d * 1.39 * 0.065) + 2.6 * (e - 0.065) := by
  have hs := Real.sq_sqrt (by positivity : 0 ≤ d * 1.39 * 0.065)
  have h : 1.78 * d ≤ 5.2 * √(d * 1.39 * 0.065) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (5.2 : ℝ), hs]
    linarith only [hd, mul_le_mul_of_nonneg_right hd' hd]
  have he' := sub_nonneg.mpr he
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) he'),
    ?_⟩
  have hh : 6 * d ≤ 2.6 ^ 2 := by linarith only [hd']
  linarith only [hs, mul_le_mul_of_nonneg_right h he',
    mul_le_mul_of_nonneg_right hh (sq_nonneg (e - 0.065))]

/-- The right side less the linear mean cost is largest at the lower endpoint. -/
theorem self_second_slope {z d e M : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d) (hd' : d ≤ 0.75)
    (he : 0.065 ≤ e) (hZ : z * (1 + 6 * e) ≤ 2.323) (hM : 7.96 ≤ M) :
    let R := 1 + 6 * e
    R * ((0.194 + 0.144 * z * R) / 4 + 0.172 * d) + 1.35 * √(d * R * e) - M * e ≤
      1.39 * ((0.194 + 0.144 * z * 1.39) / 4 + 0.172 * d) +
        1.35 * √(d * 1.39 * 0.065) - M * 0.065 := by
  dsimp only
  have he' := sub_nonneg.mpr he
  have h : z * (1 + 6 * e + 1.39) ≤ 2 * 2.323 := by
    linarith only [hZ, mul_nonneg hz he']
  have hs : 6 * (0.194 / 4 + 0.144 / 4 * (z * (1 + 6 * e + 1.39)) + 0.172 * d) +
      1.35 * 2.6 ≤ 5.7 := by linarith only [h, hd']
  linarith only [second_sqrt_slope hd hd' he, mul_le_mul_of_nonneg_right hs he',
    mul_le_mul_of_nonneg_right hM he', he']

end HarmonicMap
