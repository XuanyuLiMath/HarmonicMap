module

public import Mathlib.Analysis.Real.Sqrt
import HarmonicMap.SixSphere.SelfXOPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The even source in angular degree one

III.4F.2 of `main.tex`, (WH7). Weighted Cauchy bounds the higher
projection. Completing its square against the coefficient of l
keeps the estimate valid when the high-mode budget vanishes.
-/

public section

namespace HarmonicMap

/-- The two parts of the even source are absorbed by the mass and the higher projection. -/
theorem self_wh_seven (X V l σ p q : ℝ) (hl : 0 ≤ l) (hs : 12 * X ^ 2 + 160 * V ^ 2 ≤ σ) :
    Real.sqrt l / Real.sqrt 6 * ((1.7 * X + 56.5 * V) * p + (43 * X + 11.5 * V) * q) ≤
      p ^ 2 + 32.35 * σ * q ^ 2 + l * (1.7 * X + 56.5 * V) ^ 2 / 24 + 0.20 * l := by
  have h₁ : ((1.7 * X + 56.5 * V) / Real.sqrt 6) ^ 2 ≤
      4 * 1 * (1 / 24 * (1.7 * X + 56.5 * V) ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have h₂ : ((43 * X + 11.5 * V) / Real.sqrt 6) ^ 2 ≤ 4 * 0.20 * (32.35 * σ) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith only [hs, sq_nonneg (43 * 160 * V - 11.5 * 12 * X), sq_nonneg X, sq_nonneg V]
  have hp := self_xo_complete (by norm_num) h₁ p (Real.sqrt l)
  have hq := self_xo_complete (by norm_num) h₂ (Real.sqrt l) q
  rw [Real.sq_sqrt hl] at hp hq
  simp only [div_eq_mul_inv] at hp hq ⊢
  linarith only [hp, hq]

end HarmonicMap
