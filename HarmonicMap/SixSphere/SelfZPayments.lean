module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Adjacent degree payments for the positive diagonal variations

III.1.13, `main.tex` lines 7801–7814. The degree-six contribution leaves
`12 H + 5.18` at degree four. In (QC), retain `3.32 θ` after covering
the part of the adjacent coefficient proportional to θ.
-/

public section

namespace HarmonicMap

/-- The degree-four and degree-two coefficients cover both adjacent pairs
after the losses in III.1.13. -/
theorem self_z_payments {H X d θ : ℝ} (hX : X ≤ 1.89) (_hd : 0 ≤ d) (hd' : d ≤ 0.30)
    (hθ : 0.10 ≤ θ) (hH : 0.52426 ≤ H) (hH' : H ≤ 0.5895) :
    let β : ℝ := 0.4
    let γ : ℝ := 0.02
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * X / 3)
      - 4 / 11 * (1 - θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α * Dm)) * θ
    let P := 0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ
    let h₄ := 12 * H + 5.18
    let h₆ := 42 * H + 4.36
    0 < h₄ ∧ 0 < h₆ ∧ h₄ + 18.7 / h₆ ≤ 12 * H + 5.90 ∧
      136.9 / h₄ * P ≤ QC 0.72 - 0.75 := by
  intro β γ a h₀ T G L J Dm QC P h₄ h₆
  have h4 : 11.47 < h₄ := by unfold h₄; linarith only [hH]
  have h4p : 0 < h₄ := by linarith only [h4]
  have h6 : 0 < h₆ := by unfold h₆; linarith only [hH]
  refine ⟨h4p, h6, ?_, ?_⟩
  · have h : 18.7 / h₆ ≤ 0.72 := by
      rw [div_le_iff₀ h6]
      unfold h₆
      linarith only [hH]
    unfold h₄
    linarith only [h]
  · have hq : 7.07 - 10 * H + 5.0 * θ ≤ QC 0.72 := by
      dsimp only [QC, Dm, G, T, J, L, h₀, a, γ, β]
      linarith only [hX, hθ]
    have hc : 136.9 / h₄ * (0.146 + 0.056 * (X - 2)) ≤ 1.68 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h4p]
      linarith only [hX, h4]
    have hb : 136.9 / h₄ * (0.098 * d + 0.036) ≤ 7.07 - 10 * H + 3.32 * 0.10 - 0.75 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h4p]
      unfold h₄
      linarith only [hd', hH', mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hH')]
    have hθ0 : 0 ≤ θ := by linarith only [hθ]
    unfold P
    rw [mul_add, ← mul_assoc]
    linarith only [hb, hq, hθ, mul_le_mul_of_nonneg_right hc hθ0]

end HarmonicMap
