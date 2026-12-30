module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Quadratic payments in the two comparisons after (TH)

III.1.10, `main.tex` lines 7035–7054. The coefficients of θ left after
paying for the adjacent pair of degrees two and four can be used in
the concentration estimates, including at zero quadratic mass.
-/

public section

namespace HarmonicMap

/-- Stated once for its uses here and in `SelfJPayments`. -/
theorem self_ab_quadratic_payment {p h H X d θ Q k b r y : ℝ} (hθ : 0 ≤ θ)
    (hc : p / h * (0.146 + 0.056 * (X - 2)) ≤ r)
    (hq : k - 10 * H + (b + r) * θ ≤ Q) :
    p / h * (0.098 * d + 0.036 + (0.146 + 0.056 * (X - 2)) * θ) - Q + y * d ≤
      -(k - 10 * H + b * θ - y * d - p * (0.098 * d + 0.036) / h) := by
  rw [mul_add, ← mul_assoc, div_mul_eq_mul_div]
  linarith only [hq, mul_le_mul_of_nonneg_right hc hθ]

/-- Row A retains 1.44 times θ after the degree-two payment. -/
theorem self_a_payments {H X d θ : ℝ} (hX : X ≤ 2.19) (hd : 0 ≤ d) (hd' : d ≤ 0.36)
    (hθ : 0 ≤ θ) (hH : 0.4072 ≤ H) :
    let β : ℝ := 0.32
    let γ : ℝ := 0
    let a : ℝ := 0.56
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
    let h₄ := 12 * H + 2.74 - 0.60 * d
    let h₆ := 42 * H + 4.98 - 0.57 * d - 1
    0 < h₄ ∧ 0 < h₆ ∧ h₄ + 19.2 / h₆ ≤ 12 * H + 3.69 - 0.57 * d ∧
      107 / h₄ * P - QC 0.50 + 0.40 * d ≤
        -(5.81 - 10 * H + 1.44 * θ - 0.40 * d - 107 * (0.098 * d + 0.036) / h₄) := by
  intro β γ a h₀ T G L J Dm QC P h₄ h₆
  have hdI : d ∈ Set.Icc (0 : ℝ) 0.36 := ⟨hd, hd'⟩
  have h4 : 7.41 < h₄ := by unfold h₄; linarith only [hH, hdI.2]
  have h4p : 0 < h₄ := by linarith only [h4]
  have h6 : 0 < h₆ := by unfold h₆; linarith only [hH, hd']
  refine ⟨h4p, h6, ?_, ?_⟩
  · have h : 19.2 / h₆ ≤ 0.95 := by
      rw [div_le_iff₀ h6]
      unfold h₆
      linarith only [hH, hd']
    unfold h₄
    linarith only [h, hd]
  · refine self_ab_quadratic_payment (r := 2.28) hθ ?_ ?_
    · rw [div_mul_eq_mul_div, div_le_iff₀ h4p]
      linarith only [hX, h4]
    · dsimp only [QC, Dm, G, T, J, L, h₀, a, γ, β]
      linarith only [hX, hθ]

/-- Row B retains 1.84 times θ after the degree-two payment. -/
theorem self_b_payments {H X d θ : ℝ} (hX : X ≤ 2.19) (hd : 0 ≤ d) (hd' : d ≤ 0.335)
    (hθ : 0 ≤ θ) (hH : 0.6094 ≤ H) :
    let β : ℝ := 0.465
    let γ : ℝ := 0.015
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
    let h₄ := 12 * H + 3.38 - 0.54 * d
    let h₆ := 42 * H + 6.01 - 0.54 * d - 1
    0 < h₄ ∧ 0 < h₆ ∧ h₄ + 32.5 / h₆ ≤ 12 * H + 4.46 - 0.54 * d ∧
      166.5 / h₄ * P - QC 0.56 + 0.345 * d ≤
        -(7.935 - 10 * H + 1.84 * θ - 0.345 * d - 166.5 * (0.098 * d + 0.036) / h₄) := by
  intro β γ a h₀ T G L J Dm QC P h₄ h₆
  have hdI : d ∈ Set.Icc (0 : ℝ) 0.335 := ⟨hd, hd'⟩
  have h4 : 10.50 < h₄ := by unfold h₄; linarith only [hH, hdI.2]
  have h4p : 0 < h₄ := by linarith only [h4]
  have h6 : 0 < h₆ := by unfold h₆; linarith only [hH, hd']
  refine ⟨h4p, h6, ?_, ?_⟩
  · have h : 32.5 / h₆ ≤ 1.08 := by
      rw [div_le_iff₀ h6]
      unfold h₆
      linarith only [hH, hd']
    unfold h₄
    linarith only [h]
  · refine self_ab_quadratic_payment (r := 2.50) hθ ?_ ?_
    · rw [div_mul_eq_mul_div, div_le_iff₀ h4p]
      linarith only [hX, h4]
    · dsimp only [QC, Dm, G, T, J, L, h₀, a, γ, β]
      linarith only [hX, hθ]

end HarmonicMap
