module

public import HarmonicMap.Defs.SelfNN
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lower estimate for the two trace projections

III.7D.1 of `main.tex`. Use the lower endpoints of the two rows
in (FI14) before adding the constant shift in (FI21).
-/

public section

namespace HarmonicMap

private theorem ny_row {p X V Y H l u m n c d e f : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : |Y| ≤ X * V)
    (h : selfNNEstimate p X V Y H l u m n c d e f)
    (hn : n ≤ 0) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f) :
    (l - c) * X ^ 2 + (m - d) * X * V - (e + f) * V ^ 2 ≤ H := by
  obtain ⟨a, b, E, ha, hb, rfl, he⟩ := h
  have hY : m * (X * V) ≤ b * Y :=
    (mul_le_mul_of_nonneg_right hb.1 (mul_nonneg hx hv)).trans
      (mul_le_mul_of_nonpos_left (le_trans (le_abs_self _) hy) (hb.2.trans hn))
  have h₁ : p * (c * X ^ 2 + d * X * V) ≤ c * X ^ 2 + d * X * V :=
    mul_le_of_le_one_left (by positivity) hp'
  have h₂ : f * p ≤ f := by simpa using mul_le_mul (le_refl f) hp' hp hf
  linarith only [mul_le_mul_of_nonneg_right ha.1 (sq_nonneg X), hY, (abs_le.mp he).1, h₁,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg V)]

/-- The lower trace bound before the constant shift. -/
theorem self_ny_low {p X V Y H J k : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : |Y| ≤ X * V) (hk : 0.33 ≤ k) (hk' : k ≤ 0.71)
    (h₃ : selfNNEstimate p X V Y H 26.3 31.1 (-66.9) (-58.1) 5.5 15.2 13.3 8.6)
    (h₅ : selfNNEstimate p X V Y J (-7.3) (-2.3) (-15.3) (-9.7) 1.1 3.3 2.8 1.9) :
    14.8 * X ^ 2 - 96 * X * V - 26 * V ^ 2 ≤ H + k * J := by
  have hH := ny_row hp hp' hx hv hy h₃ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hJ := ny_row hp hp' hx hv hy h₅ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h₁ : -8.4 * X ^ 2 - 18.6 * X * V - 4.7 * V ^ 2 ≤ J := by linarith only [hJ]
  have h₂ : -8.4 * X ^ 2 - 18.6 * X * V - 4.7 * V ^ 2 ≤ 0 := by
    linarith only [sq_nonneg X, mul_nonneg hx hv, sq_nonneg V]
  have h₃' := (mul_le_mul_of_nonpos_right hk' h₂).trans
    (mul_le_mul_of_nonneg_left h₁ (by linarith only [hk]))
  linarith only [hH, h₃', sq_nonneg X, mul_nonneg hx hv, sq_nonneg V]

/-- The positive constant shift gives the lower bound in units of the strong mass. -/
theorem self_ny_floor (X V t : ℝ) (hg : 20 * X ^ 2 + 280 * V ^ 2 ≤ t) :
    -0.27 * (20 * X ^ 2 + 280 * V ^ 2) ≤
      14.8 * X ^ 2 - 96 * X * V - 26 * V ^ 2 + 0.30 * t := by
  linarith only [hg, sq_nonneg (X - 2 * V), sq_nonneg X, sq_nonneg V]

end HarmonicMap
