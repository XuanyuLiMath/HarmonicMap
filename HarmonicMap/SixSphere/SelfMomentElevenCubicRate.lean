module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The cubic coefficient in the moment comparison

III.3E.6, `main.tex` lines 13469–13486. Bound the Frobenius norm
by the two contributions of X and V. Completing a square in V
then gives the normalized coefficient F₃ in (M.11).
-/

public section

namespace HarmonicMap

/-- The scalar bound for the strong zonal projection onto the cubic in (M.11). -/
theorem self_moment_eleven_cubic_rate {X V T R : ℝ}
    (hx : 0 ≤ X) (hv : 0 ≤ V) (ht : 0 ≤ T) (hr : 0 ≤ R)
    (hn : 12 * X ^ 2 + 168 * V ^ 2 = 1)
    (hT : T ≤ 0.6 * X + 8 * V) (hR : R ≤ 0.3 * X + 64 * V) :
    (7 * Real.sqrt (32 / 2079) / 16 * Real.sqrt 6) *
      Real.sqrt (500 * T ^ 2 * X ^ 2 + X ^ 2 * R ^ 2) ≤ 0.367 := by
  have hc : 7 * Real.sqrt (32 / 2079) / 16 * Real.sqrt 6 ≤ 0.133 := by
    apply le_of_sq_le_sq _ (by norm_num)
    simp only [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have h : 500 * T ^ 2 + R ^ 2 ≤ (13.43 * X + 190 * V) ^ 2 := by
    linarith only [pow_le_pow_left₀ ht hT 2, pow_le_pow_left₀ hr hR 2, sq_nonneg X,
      mul_nonneg hx hv, sq_nonneg V]
  have hF : Real.sqrt (500 * T ^ 2 * X ^ 2 + X ^ 2 * R ^ 2) ≤ X * (13.43 * X + 190 * V) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg X)]
  refine (mul_le_mul hc hF (Real.sqrt_nonneg _) (by norm_num)).trans ?_
  linarith only [hn, sq_nonneg (123.312 * V - 25.27 * X), sq_nonneg X]

end HarmonicMap
