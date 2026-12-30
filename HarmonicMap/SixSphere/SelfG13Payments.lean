module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Payments for adjacent degrees in the improved stress comparison

III.1.21, `main.tex` lines 9263–9423. Use the earlier projection estimate
and the sharper bounds on the spread and first axis.
-/

public section

namespace HarmonicMap

/-- Stated once for its uses here and in `SelfStressPayments`. -/
theorem self_g_thirteen_payment_affine {X d θ z p h Q b : ℝ} (hh : 0 < h) (hz : z ≤ θ)
    (hq : b + 2 * (θ - z) ≤ Q)
    (hb : p * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * z) ≤ b * h)
    (hc : p * (0.146 + 0.056 * (X - 2)) ≤ 2 * h) :
    p / h * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ) ≤ Q := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hh]
  linarith only [hb, mul_le_mul_of_nonneg_right hq hh.le,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hz)]

/-- Payment at degree two with the improved concentration threshold. -/
theorem self_g_thirteen_payments {H X d θ : ℝ}
    (hX : X ≤ 1.754) (hd : d ≤ 0.194) (hθ : 0.22 ≤ θ)
    (hH : 0.57375 ≤ H) (hH' : H ≤ 0.641) :
    let a : ℝ := 0.60
    let γ : ℝ := 0
    let G := 0.36 + 0.425 * (0.756 - 7 * 0.030)
    let L := 0.425 * a ^ 2
    let J := 18 * 0.425 * (a * (4.5 - 7.1 * a))
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α₀ : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * X / 3)
      - 4 / 11 * (1 - θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α₀ * Dm)) * θ
    let P := 0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ
    let h₄ := 12 * H + 4.62
    let h₆ := 42 * H + 2.50
    0 < h₄ ∧ 0 < h₆ ∧ h₄ + 15.6 / h₆ ≤ 12 * H + 5.22 ∧
      116.3 / h₄ * P ≤ QC 0.90 + 0.2008125 * (4 / 11) * (1 - θ) - 0.78 := by
  intro a γ G L J Dm QC P h₄ h₆
  have h4 : 0 < h₄ := by unfold h₄; linarith only [hH]
  have h6 : 0 < h₆ := by unfold h₆; linarith only [hH]
  refine ⟨h4, h6, ?_, self_g_thirteen_payment_affine (b := 7.25 - 10 * H) h4 hθ ?_ ?_ ?_⟩
  · rw [← le_sub_iff_add_le', div_le_iff₀ h6]
    unfold h₄ h₆
    linarith only [hH]
  · dsimp only [QC, Dm, G, J, L, a, γ]
    linarith only [hX, hθ]
  · unfold h₄
    linarith only [hd, hX, hH', mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hH')]
  · unfold h₄
    linarith only [hX, hH]

end HarmonicMap
