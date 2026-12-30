module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Upper bound for the second coefficient of the raising source

III.7B.4 of `main.tex`. In the J_b row of (FI13), eliminating the
first coordinate gives a signed numerator controlled by the lower
bounds on the two source coefficients.
-/

public section

namespace HarmonicMap

/-- The second coordinate of the low minimizer is negative in the J_b row. -/
theorem self_nf_upper {A P E x y : ℝ} (ha : 32.85 ≤ A) (hp : -6.786 ≤ P) (hp' : P ≤ 0)
    (he : 0 < E) (he' : E ≤ 109.68) (hb : 0 < A - P ^ 2 / E)
    (hx : -213.8 ≤ x) (hy : 174 ≤ y) :
    let z := -(x - P / E * y) / (2 * (A - P ^ 2 / E))
    (-y) / (2 * E) - P / E * z ≤ -0.58 := by
  intro z
  have hA : 0 ≤ A := by linarith only [ha]
  have hd : 0 < A * E - P ^ 2 := sub_pos.mpr ((div_lt_iff₀ he).mp (sub_pos.mp hb))
  have hd' : 0 < 2 * (A * E - P ^ 2) := by linarith only [hd]
  have h₁ : z * (2 * (A - P ^ 2 / E)) = -(x - P / E * y) :=
    div_mul_cancel₀ _ (by linarith only [hb])
  have h₂ := div_mul_cancel₀ P he.ne'
  have h₃ := div_mul_cancel₀ (P ^ 2) he.ne'
  have h₄ : (-y) / (2 * E) * (2 * E) = -y := div_mul_cancel₀ _ (by linarith only [he])
  have hz₁ : z * (2 * (A * E - P ^ 2)) = P * y - E * x := by
    linear_combination E * h₁ + 2 * z * h₃ + y * h₂
  have hz : -y / (2 * E) - P / E * z = (P * x - A * y) / (2 * (A * E - P ^ 2)) := by
    rw [eq_div_iff hd'.ne']
    apply mul_right_cancel₀ he.ne'
    linear_combination (A * E - P ^ 2) * h₄ - 2 * z * (A * E - P ^ 2) * h₂ - P * hz₁
  rw [hz, div_le_iff₀ hd']
  linarith only [mul_le_mul_of_nonpos_left hx hp', hp, mul_le_mul_of_nonneg_left hy hA,
    mul_le_mul_of_nonneg_left he' hA, ha, sq_nonneg P]

end HarmonicMap
