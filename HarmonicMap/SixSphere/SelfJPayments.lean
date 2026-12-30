module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Quadratic payments in the two uses of (JW0)

III.1.12, `main.tex` lines 7437–7467. The coefficients of θ left after
paying for the adjacent pair of degrees two and four can be used in
the concentration estimates, including at zero quadratic mass.
-/

public section

namespace HarmonicMap

private theorem j_quadratic_payment {p h H X d θ Q k b r y : ℝ} (hθ : 0 ≤ θ)
    (hc : p / h * (0.146 + 0.056 * (X - 2)) ≤ r)
    (hq : k - 10 * H + (b + r) * θ ≤ Q) :
    p / h * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ) - Q + y * d ≤
      -(k - 10 * H + b * θ - y * d - p * (0.098 * d + 0.036) / h) := by
  rw [mul_add, ← mul_assoc, div_mul_eq_mul_div]
  linarith only [hq, mul_le_mul_of_nonneg_right hc hθ]

/-- Row one retains 2.00 times θ after the degree-two payment. -/
theorem self_j_one_payments {H X d θ : ℝ} (hX : X ≤ 2) (hd : 0 ≤ d) (hd' : d ≤ 0.335)
    (hθ : 0 ≤ θ) (hH : 0.45217 ≤ H) :
    let β : ℝ := 0.345
    let γ : ℝ := 0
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
    let h₄ := 12 * H + 3 - 0.60 * d
    let h₆ := 42 * H + 4.98 - 0.60 * d - 1
    0 < h₄ ∧ 0 < h₆ ∧ h₄ + 16.72 / h₆ ≤ 12 * H + 3.74 - 0.60 * d ∧
      110.6 / h₄ * P - QC 0.50 + 0.43 * d ≤
        -(6.09 - 10 * H + 2.00 * θ - 0.43 * d - 110.6 * (0.098 * d + 0.036) / h₄) := by
  intro β γ a h₀ T G L J Dm QC P h₄ h₆
  have hdI : d ∈ Set.Icc (0 : ℝ) 0.335 := ⟨hd, hd'⟩
  have h4 : 8.21 < h₄ := by unfold h₄; linarith only [hH, hdI.2]
  have h4p : 0 < h₄ := by linarith only [h4]
  have h6 : 0 < h₆ := by unfold h₆; linarith only [hH, hd']
  refine ⟨h4p, h6, ?_, ?_⟩
  · have h : 16.72 / h₆ ≤ 0.74 := by
      rw [div_le_iff₀ h6]
      unfold h₆
      linarith only [hH, hd']
    unfold h₄
    linarith only [h]
  · refine j_quadratic_payment (r := 1.97) hθ ?_ ?_
    · rw [div_mul_eq_mul_div, div_le_iff₀ h4p]
      linarith only [hX, h4]
    · dsimp only [QC, Dm, G, T, J, L, h₀, a, γ, β]
      linarith only [hX, hθ]

/-- Row two retains 2.42 times θ after the degree-two payment. -/
theorem self_j_two_payments {H X d θ : ℝ} (hX : X ≤ 2) (hd : 0 ≤ d) (hd' : d ≤ 0.30)
    (hθ : 0 ≤ θ) (hH : 0.678385 ≤ H) :
    let β : ℝ := 0.51
    let γ : ℝ := 0
    let a : ℝ := 0.59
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
    let h₄ := 12 * H + 3.27 - 0.51 * d
    let h₆ := 42 * H + 5.08 - 0.51 * d - 1
    0 < h₄ ∧ 0 < h₆ ∧ h₄ + 30.7 / h₆ ≤ 12 * H + 4.23 - 0.51 * d ∧
      180.1 / h₄ * P - QC 0.60 + 0.31 * d ≤
        -(8.45 - 10 * H + 2.42 * θ - 0.31 * d - 180.1 * (0.098 * d + 0.036) / h₄) := by
  intro β γ a h₀ T G L J Dm QC P h₄ h₆
  have hdI : d ∈ Set.Icc (0 : ℝ) 0.30 := ⟨hd, hd'⟩
  have h4 : 11.25 < h₄ := by unfold h₄; linarith only [hH, hdI.2]
  have h4p : 0 < h₄ := by linarith only [h4]
  have h6 : 0 < h₆ := by unfold h₆; linarith only [hH, hd']
  refine ⟨h4p, h6, ?_, ?_⟩
  · have h : 30.7 / h₆ ≤ 0.96 := by
      rw [div_le_iff₀ h6]
      unfold h₆
      linarith only [hH, hd']
    unfold h₄
    linarith only [h]
  · refine j_quadratic_payment (r := 2.34) hθ ?_ ?_
    · rw [div_mul_eq_mul_div, div_le_iff₀ h4p]
      linarith only [hX, h4]
    · dsimp only [QC, Dm, G, T, J, L, h₀, a, γ, β]
      linarith only [hX, hθ]

end HarmonicMap
