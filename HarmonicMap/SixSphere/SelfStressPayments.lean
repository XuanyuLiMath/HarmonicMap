module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Adjacent degree payments for the two stress variations

III.1.16, `main.tex` lines 8390–8427. Use the original affine upper
bound on the degree-two coupling. At the lower endpoint of θ the
comparison reduces to a quadratic in the height. The remaining slope
is controlled separately.
-/

public section

namespace HarmonicMap

private theorem stress_payment_affine {X d θ z p h Q b : ℝ} (hh : 0 < h) (hz : z ≤ θ)
    (hq : b + 2 * (θ - z) ≤ Q)
    (hb : p * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * z) ≤ b * h)
    (hc : p * (0.146 + 0.056 * (X - 2)) ≤ 2 * h) :
    p / h * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ) ≤ Q := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hh]
  linarith only [hb, mul_le_mul_of_nonneg_right hq hh.le,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hz)]

/-- The two adjacent payments in rows I and II, retaining the stress
contribution to the degree-two coefficient. -/
theorem self_stress_payments {H X d θ β τ α c' q₀ p₂ p₄ k₄ k₆ C₄ : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ α = 0.90 ∧ c' = 0.240975 ∧ q₀ = 0.715 ∧
              p₂ = 114.4 ∧ p₄ = 15.6 ∧ k₄ = 4.62 ∧ k₆ = 2.50 ∧ C₄ = 5.22 ∧
              X ≤ 1.89 ∧ d ≤ 0.25 ∧ 0.20 ≤ θ ∧ 0.57375 ≤ H ∧ H ≤ 0.641) ∨
            (β = 0.48 ∧ τ = 0.0475 ∧ α = 0.72 ∧ c' = 0.3024 ∧ q₀ = 0.68 ∧
              p₂ = 123 ∧ p₄ = 13.7 ∧ k₄ = 5 ∧ k₆ = 2.8 ∧ C₄ = 5.6 ∧
              X ≤ 1.693 ∧ d ≤ 0.08 ∧ 0.42 ≤ θ ∧ 0.648 ≤ H ∧ H ≤ 0.717)) :
    let a : ℝ := 0.60
    let γ : ℝ := 0
    let G := 0.36 + β * (0.756 - 7 * τ)
    let L := β * a ^ 2
    let J := 18 * β * (a * (4.5 - 7.1 * a))
    let Dm := (110 * L + 5 * J) / 7
    let QC := fun α : ℝ =>
      8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * X / 3)
      - 4 / 11 * (1 - θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9 + 4 / 3 * (Dm - α * Dm)) * θ
    let P := 0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ
    let h₄ := 12 * H + k₄
    let h₆ := 42 * H + k₆
    0 < h₄ ∧ 0 < h₆ ∧ h₄ + p₄ / h₆ ≤ 12 * H + C₄ ∧
      p₂ / h₄ * P ≤ QC α + c' * (4 / 11) * (1 - θ) - q₀ := by
  intro a γ G L J Dm QC P h₄ h₆
  rcases hrow with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hX, hd, hθ, hH, hH'⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hX, hd, hθ, hH, hH'⟩
  · have h4 : 0 < h₄ := by unfold h₄; linarith only [hH]
    have h6 : 0 < h₆ := by unfold h₆; linarith only [hH]
    refine ⟨h4, h6, ?_, stress_payment_affine (b := 7.238 - 10 * H) h4 hθ ?_ ?_ ?_⟩
    · rw [← le_sub_iff_add_le', div_le_iff₀ h6]
      unfold h₄ h₆
      linarith only [hH]
    · dsimp only [QC, Dm, G, J, L, a, γ]
      linarith only [hX, hθ]
    · unfold h₄
      linarith only [hd, hX, hH', mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hH')]
    · unfold h₄
      linarith only [hX, hH]
  · have h4 : 0 < h₄ := by unfold h₄; linarith only [hH]
    have h6 : 0 < h₆ := by unfold h₆; linarith only [hH]
    refine ⟨h4, h6, ?_, stress_payment_affine (b := 8.77 - 10 * H) h4 hθ ?_ ?_ ?_⟩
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
