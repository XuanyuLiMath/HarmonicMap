module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Final determinant for the reflection-even strong block

III.3C.4, `main.tex` lines 12799–12812. The endpoint estimate uses
the uniform trace coefficient 0.46. Interpolating with the identity
at zero spread gives the strong-block contribution to (RE10).
-/

public section

namespace HarmonicMap

/-- The diagonal and off-diagonal costs absorb the commutator and trace terms. -/
theorem self_even_ten_finish {m P D O Q : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hP : 0 ≤ P) (hD : 0 ≤ D) (hO : 0 ≤ O) (hQ₀ : 0 ≤ Q) (hQ : Q ^ 2 = D ^ 2 + O ^ 2) :
    let u := m / 0.243
    (23.4 - 51.1 * m) * Q ^ 2 - m * 12.4 * P * Q ≤
      (23.4 * (1 - u) + 13.08 * u) * D ^ 2 + (23.4 * (1 - u) + 17.10 * u) * O ^ 2 -
      2 * (1.35 * u) * P * D - 1.223 * u * Q ^ 2 - 2 * (0.068 * u) * P * Q -
      1.185 * u * O ^ 2 - 3.39 * u * D * O - 2 * (0.46 * u) * P * O := by
  intro u
  have hdet : 11 * Q ^ 2 ≤ 11.85 * D ^ 2 + 14.68 * O ^ 2 - 3.39 * D * O := by
    linarith only [hQ, sq_nonneg (D - 2 * O), mul_nonneg hD hO, sq_nonneg O]
  have hmix : 1.35 * D + 0.46 * O ≤ 1.432 * Q := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hQ, sq_nonneg Q, sq_nonneg (0.46 * D - 1.35 * O)]
  have hend : (23.4 - 51.1 * 0.243) * Q ^ 2 - 0.243 * 12.4 * P * Q ≤
      13.08 * D ^ 2 + 17.10 * O ^ 2 - 2 * 1.35 * P * D - 1.223 * Q ^ 2 -
      2 * 0.068 * P * Q - 1.185 * O ^ 2 - 3.39 * D * O - 2 * 0.46 * P * O := by
    linarith only [hQ, hdet, mul_le_mul_of_nonneg_left hmix hP, mul_nonneg hP hQ₀,
      sq_nonneg D, sq_nonneg O]
  have hu : 0 ≤ u := by unfold u; positivity
  have hu' : 0 ≤ 1 - u := sub_nonneg.mpr ((div_le_one (by norm_num : (0 : ℝ) < 0.243)).mpr hm')
  have hzero := mul_le_mul_of_nonneg_left hQ.le hu'
  have hone := mul_le_mul_of_nonneg_left hend hu
  have hmu : m = u * 0.243 := (div_mul_cancel₀ m (by norm_num : (0.243 : ℝ) ≠ 0)).symm
  rw [hmu]
  linarith only [hzero, hone]

end HarmonicMap
