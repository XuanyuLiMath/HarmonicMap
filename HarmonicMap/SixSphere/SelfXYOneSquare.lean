module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The weighted pairing in (XY1)

III.4C.1, `main.tex` lines 14673–14685. Weight the nonconstant
angular part of the squared profile by 2.3 and the corresponding
part of the linear functional by its reciprocal.
-/

public section

namespace HarmonicMap

/-- Weighted Cauchy for the two angular components, including the factor 0.2 in (XY1). -/
theorem self_xy_one_pair {A B Y Z y z p q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : p ^ 2 ≤ A * y) (hq : q ^ 2 ≤ B * z)
    (hs : y + z ≤ Y + Z) (ho : z ≤ 4 * Z) :
    (0.2 * (p + q)) ^ 2 ≤ 0.04 * (A + B / 2.3) * (Y + 6.2 * Z) := by
  have hq' : q ^ 2 ≤ B / 2.3 * (2.3 * z) := by
    rw [← mul_assoc, div_mul_cancel₀ _ (by norm_num)]
    exact hq
  have hm : 2 * p * q ≤ A * (2.3 * z) + B / 2.3 * y := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul hp hq' (sq_nonneg q) (mul_nonneg hA hy),
      sq_nonneg (A * (2.3 * z) - B / 2.3 * y)]
  have hw : y + 2.3 * z ≤ Y + 6.2 * Z := by linarith only [hs, ho]
  have hc : (p + q) ^ 2 ≤ (A + B / 2.3) * (y + 2.3 * z) := by
    linarith only [hp, hq', hm]
  have hl : 0 ≤ Y + 6.2 * Z := by positivity
  have hu := mul_le_mul hw (le_refl (A + B / 2.3)) (by positivity) hl
  linarith only [hc, hu]

/-- The two norm bounds on the functional suffice for the claimed diagonal costs. -/
theorem self_xy_one_square {A B Y Z j t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (h₁ : A ≤ 2.21 ^ 2 * j ^ 2)
    (h₂ : A + B ≤ 6.43 ^ 2 * j ^ 2)
    (h₃ : t ^ 2 ≤ 0.04 * (A + B / 2.3) * (Y + 6.2 * Z)) :
    |t| ≤ 0.60 * j ^ 2 + 0.346 * Y + 2.15 * Z := by
  have hc : 0.04 * (A + B / 2.3) ≤ 0.8304 * j ^ 2 := by
    linarith only [h₁, h₂, sq_nonneg j, div_mul_cancel₀ B (by norm_num : (2.3 : ℝ) ≠ 0)]
  have hw : 0.346 * (Y + 6.2 * Z) ≤ 0.346 * Y + 2.15 * Z := by linarith only [hZ]
  have hm := mul_le_mul hw hc (by positivity) (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [h₃, hm, sq_nonneg (0.60 * j ^ 2 - (0.346 * Y + 2.15 * Z))]

end HarmonicMap
