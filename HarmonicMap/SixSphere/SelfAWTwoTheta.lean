module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Costs of the θ sources in degree two

III.4C.3, (4C.6)–(4C.7) of `main.tex`. Use the bound on K₀
before completing the square. This covers zero spread without
dividing by either p or K₀.
-/

public section

namespace HarmonicMap

private theorem aw_two_weight {r p k : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hk : k ^ 2 ≤ 50.61 * p ^ 2) (a b d : ℝ) (hd : 0 < d) :
    2 * r * k * (a * b) ≤ r * d * p ^ 2 * b ^ 2 + 50.61 / d * a ^ 2 := by
  have hh : 2 * k * (a * b) ≤ d * p ^ 2 * b ^ 2 + 50.61 / d * a ^ 2 := by
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add, ← mul_assoc d (50.61 / d), mul_div_cancel₀ _ hd.ne']
    linarith only [sq_nonneg (d * k * b - 50.61 * a),
      mul_le_mul_of_nonneg_right hk (sq_nonneg (d * b))]
  linarith only [mul_le_mul_of_nonneg_left hh hr,
    mul_le_mul_of_nonneg_right hr' (show 0 ≤ 50.61 / d * a ^ 2 by positivity)]

/-- The two sources after taking components along the unit direction θ. -/
theorem self_aw_two_theta {r p k : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p) (A B u w : ℝ) :
    2 * r * k * (A * u + B * w) ≤
      r * (37 * p ^ 2 * u ^ 2 + 52 * p ^ 2 * w ^ 2) + 50.61 / 37 * A ^ 2 + 50.61 / 52 * B ^ 2 := by
  have h : k ^ 2 ≤ 50.61 * p ^ 2 := by
    linarith only [pow_le_pow_left₀ hk hk' 2, sq_nonneg p]
  linarith only [aw_two_weight hr hr' h A u 37 (by norm_num), aw_two_weight hr hr' h B w 52
    (by norm_num)]

/-- The integrated price fits into the radial reserve in (4C.6). -/
theorem self_aw_two_reserve {I J b v α H E : ℝ} (hH : 0 ≤ H) (hE : 0 ≤ E)
    (hi : I ≤ 0.225 * b ^ 2 + 0.25 * v ^ 2 + 1.01 * H)
    (hj : J ≤ 0.08 * α ^ 2 + 1.01 * E) :
    50.61 / 37 * I + 50.61 / 52 * J ≤
      0.311 * b ^ 2 + 0.35 * v ^ 2 + 1.4 * H + E + 0.08 * α ^ 2 := by
  linarith only [hi, hj, hH, hE, sq_nonneg b, sq_nonneg v, sq_nonneg α]

end HarmonicMap
