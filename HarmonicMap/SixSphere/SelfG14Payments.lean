module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Quadratic and fourth-degree payments for (J9)

III.1.22, `main.tex` lines 9416–9528. The affine product bound
suffices with a fourth-degree reserve of 12H + 6.
-/

public section

namespace HarmonicMap

private theorem g_fourteen_payment_affine {X d θ z p h Q b : ℝ} (hh : 0 < h) (hz : z ≤ θ)
    (hq : b + 2.25 * (θ - z) ≤ Q)
    (hb : p * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * z) ≤ b * h)
    (hc : p * (0.146 + 0.056 * (X - 2)) ≤ 2.25 * h) :
    p / h * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ) ≤ Q := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hh]
  linarith only [hb, mul_le_mul_of_nonneg_right hq hh.le,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hz)]

/-- Payment at degree two with the improved concentration threshold. -/
theorem self_g_fourteen_payments {H X d θ : ℝ}
    (hX : X ≤ 1.754) (hd : d ≤ 0.226) (hθ : 0.135 ≤ θ)
    (hH : 0.9045 ≤ H) (hH' : H ≤ 1.008) :
    let a : ℝ := 0.59
    let γ : ℝ := 0
    let G := 0.36 + 0.68 * (2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a))
    let L := 0.68 * a ^ 2
    let J := 18 * 0.68 * (a * (4.5 - 7.1 * a))
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α₀ : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * X / 3)
      - 4 / 11 * (1 - θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α₀ * Dm)) * θ
    let P := 0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ
    let h₄ := 12 * H + 6
    let h₆ := 42 * H + 2.50
    0 < h₄ ∧ 0 < h₆ ∧ h₄ + 39.2 / h₆ ≤ 12 * H + 7.3 ∧
      275 / h₄ * P ≤ QC 0.8 - 0.113 - 0.5 := by
  intro a γ G L J Dm QC P h₄ h₆
  have h4 : 0 < h₄ := by unfold h₄; linarith only [hH]
  have h6 : 0 < h₆ := by unfold h₆; linarith only [hH]
  refine ⟨h4, h6, ?_, g_fourteen_payment_affine (b := 11.28 - 10 * H) h4 hθ ?_ ?_ ?_⟩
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
