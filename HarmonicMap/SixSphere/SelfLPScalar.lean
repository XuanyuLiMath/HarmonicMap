module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Trace and constant terms of the comparison

III.5H.2 of `main.tex`, (LP). The uniform displacement bound controls
the coefficients of the spread and the last axis. The affine bound
controls the remaining quadratic loss.
-/

public section

namespace HarmonicMap

private theorem lp_scalar_loss {ε l : ℝ} (he : 0 ≤ ε)
    (h : ε ≤ 0.01465 + 0.04176 * l) (hl : 0 ≤ l) :
    0.00914 ≤ 0.0188 - 45 * ε ^ 2 + 4.39 * ε * l := by
  rcases le_total ε 0.01465 with h₀ | h₀
  · linarith only [pow_le_pow_left₀ he h₀ 2, mul_nonneg he hl]
  · have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ ε + 0.01465 by positivity)
    linarith only [h₁, mul_le_mul_of_nonneg_right h₀ hl, hl]

/-- The scalar estimate (LP) after the global displacement bounds. -/
theorem self_lp_scalar {M H ε l p b : ℝ} (hm : 0.92038 ≤ M) (hh : H ≤ -0.0188)
    (he : 0 ≤ ε) (he' : ε ≤ 0.01865) (he'' : ε ≤ 0.01465 + 0.04176 * l)
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hp : p = 52 * b / 6.85) :
    0.00882 - 0.0012 * p ^ 2 - 0.18 * b ^ 2 - 0.014 * l ≤
      -H - 40 * ε ^ 2 / M - 1.30 * (1 + 7.90 * p ^ 2 + 27 * l) * (ε / M) ^ 2 +
        4.39 * ε * l := by
  have hM : 0 < M := by linarith only [hm]
  have h₁ : 40 * ε ^ 2 / M + 1.30 * (ε / M) ^ 2 ≤ 45 * ε ^ 2 := by
    have hx : 40 * ε ^ 2 / M ≤ 40 * ε ^ 2 / 0.92038 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hm
    have hy := pow_le_pow_left₀ (div_nonneg he hM.le)
      (div_le_div_of_nonneg_left he (by norm_num) hm) 2
    norm_num [div_eq_mul_inv] at hx hy ⊢
    linarith only [hx, hy, sq_nonneg ε]
  have h₂ : (ε / M) ^ 2 ≤ (0.01865 / 0.92038 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg he hM.le)
      ((div_le_div_of_nonneg_left he (by norm_num) hm).trans
        (div_le_div_of_nonneg_right he' (by norm_num))) 2
  have h₃ : 1.30 * 7.90 * p ^ 2 * (ε / M) ^ 2 ≤ 0.0012 * p ^ 2 + 0.18 * b ^ 2 := by
    rw [hp]
    have hb := mul_le_mul_of_nonneg_left h₂ (sq_nonneg b)
    norm_num [div_eq_mul_inv] at hb ⊢
    linarith only [hb, sq_nonneg b]
  have h₄ : 1.30 * 27 * l * (ε / M) ^ 2 ≤ 0.0145 * l := by
    linarith only [mul_le_mul_of_nonneg_left h₂ hl, hl]
  linarith only [lp_scalar_loss he he'' hl, hh, hl', h₁, h₃, h₄]

end HarmonicMap
