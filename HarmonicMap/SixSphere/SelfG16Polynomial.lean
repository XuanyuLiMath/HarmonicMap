module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The polynomial exclusion in (G16)

III.1.24, `main.tex` lines 9832–9891. Bound the rational term by a
quadratic centered at .34. Complete the square in the energy ratio at
each endpoint of the least axis. The remaining quartics are estimated
by their tangents at .23 and .243 respectively.
-/

public section

namespace HarmonicMap

private theorem sixteen_quadratic {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.388) :
    0.00248 + z * (2.3071 + 0.00997 * z - 2.0352 / (1 - 0.2407 * z)) ≤
      0.0345 - 0.10 * (z - 0.34) - 0.47 * (z - 0.34) ^ 2 := by
  have hd : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have h : (0.00248 + z * (2.3071 + 0.00997 * z) -
      (0.0345 - 0.10 * (z - 0.34) - 0.47 * (z - 0.34) ^ 2)) *
        (1 - 0.2407 * z) ≤ z * 2.0352 := by
    linarith only [mul_nonneg hz (sq_nonneg (z - 0.34)),
      sq_nonneg (z - 0.34), sq_nonneg (z - 0.33)]
  rw [← le_div_iff₀ hd, mul_div_assoc] at h
  linarith only [h]

private theorem sixteen_left {a : ℝ} (ha : 0 ≤ a) (z : ℝ) :
    0.0345 - 0.10 * (z - 0.34) - 0.47 * (z - 0.34) ^ 2 + 0.0001 ≤
      0.43 * a ^ 2 + 1.8 * (1.28 - 0.80 * z - 1.154 * a - 0.98 * a ^ 2) *
        (0.044 - z / 18 - 0.29 * a ^ 2) := by
  have h := sq_nonneg (a - 0.23)
  linarith only [sq_nonneg (1.1 * (z - 0.34) - 0.03696 + 0.1154 * a + 0.5156 * a ^ 2),
    mul_nonneg (sq_nonneg a) h, mul_nonneg ha h, h, sq_nonneg (a - 0.24)]

private theorem sixteen_right {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.243) (z : ℝ) :
    0.0345 - 0.10 * (z - 0.34) - 0.47 * (z - 0.34) ^ 2 + 0.0001 ≤
      0.43 * a ^ 2 + 0.063 * 0.10 +
        1.8 * (1.28 - 0.80 * z - 1.154 * a - 0.98 * a ^ 2 + 2.41 * 0.10) *
          (0.044 - z / 18 - 0.29 * a ^ 2 - 0.060 * 0.10) := by
  have h := sq_nonneg (a - 0.243)
  linarith only [sq_nonneg (1.1 * (z - 0.34) - 0.05242 + 0.1154 * a + 0.5156 * a ^ 2),
    mul_nonneg (sq_nonneg a) h, mul_nonneg ha h, h, ha']

/-- Strict positivity of the comparison polynomial for the first bound in (G16). -/
theorem self_g_sixteen_polynomial {z a ℓ : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.388)
    (ha : 0 ≤ a) (ha' : a ≤ 0.243) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) :
    0.00248 + z * (2.3071 + 0.00997 * z - 2.0352 / (1 - 0.2407 * z)) <
      0.43 * a ^ 2 + 0.063 * ℓ + 1.8 * (1.28 - 0.80 * z - 1.154 * a - 0.98 * a ^ 2 + 2.41 * ℓ) *
        (0.044 - z / 18 - 0.29 * a ^ 2 - 0.060 * ℓ) := by
  refine (sixteen_quadratic hz hz').trans_lt ?_
  linarith only [mul_le_mul_of_nonneg_right (sixteen_left ha z) (sub_nonneg.mpr hl'),
    mul_le_mul_of_nonneg_right (sixteen_right ha ha' z) hl, mul_nonneg hl (sub_nonneg.mpr hl')]

end HarmonicMap
