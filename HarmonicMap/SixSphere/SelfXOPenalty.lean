module

public import HarmonicMap.Defs.SelfSphere
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Nonnegative mean terms in the auxiliary use of (RE11)

III.4D.3 of `main.tex`, (4D.2). The same quadratic estimate
works for the strong and weak moments when γ is zero.
-/

open Finset

public section

namespace HarmonicMap

private theorem xo_penalty_scalar {M X L ℓ v τ c : ℝ}
    (hm : 0 ≤ M) (hx : 0 ≤ X) (hL : L ≤ M * X) (hl : 0 ≤ ℓ)
    (hv : 0 ≤ v) (hv' : v ≤ 0.059) (ht : τ ≤ 1.644) (hc : 0 ≤ c) (hc' : c ≤ 13.25) :
    0 ≤ (3.38 + 32.5 * v + 6.72 * ℓ) * M ^ 2 + (0.90 + 2.8125 * ℓ) * X ^ 2 -
      23 / 14 * L - v * (2.685 * X + c * M) ^ 2 / (23.4 - 51.1 * Real.sqrt v - τ) := by
  have hs : Real.sqrt v ≤ 0.243 := Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.trans (by norm_num)⟩
  have hd : 0 < 23.4 - 51.1 * Real.sqrt v - τ := by linarith only [hs, ht]
  have hr : v / (23.4 - 51.1 * Real.sqrt v - τ) ≤ 0.0064 := by
    apply (div_le_iff₀ hd).mpr
    linarith only [hv', hs, ht]
  have h₁ : (2.685 * X + c * M) ^ 2 ≤ (2.685 * X + 13.25 * M) ^ 2 := by
    apply pow_le_pow_left₀ (add_nonneg (mul_nonneg (by norm_num) hx) (mul_nonneg hc hm))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' hm)
  have h₂ := mul_le_mul hr h₁ (sq_nonneg _) (by norm_num)
  rw [div_mul_eq_mul_div] at h₂
  linarith only [h₂, hL, mul_nonneg hm hx, sq_nonneg M, sq_nonneg X,
    sq_nonneg (1.4 * M - 0.75 * X), mul_nonneg hv (sq_nonneg M),
    mul_nonneg hl (sq_nonneg M), mul_nonneg hl (sq_nonneg X)]

/-- Positivity of both mean penalties when extracting the independent bound (4D.2). -/
theorem self_xo_penalty {ℓ v τ c : ℝ} (hl : 0 ≤ ℓ)
    (hv : 0 ≤ v) (hv' : v ≤ 0.059) (ht : τ ≤ 1.644) (hc : 0 ≤ c) (hc' : c ≤ 13.25)
    (a b : Fin 7 → ℝ) :
    0 ≤ selfREPenalty ℓ v τ c a b :=
  xo_penalty_scalar (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sum_mul_le_sqrt_mul_sqrt univ a b) hl hv hv' ht hc hc'

end HarmonicMap
