module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Payments for the sixth comparison

III.1.9, `main.tex` lines 6777–6798. After the variance subtraction
the degree-six reserve pays for the adjacent loss at degree four.
The coefficient of θ in (QC) covers the corresponding loss at degree two.
-/

public section

namespace HarmonicMap

/-- The degree-four and degree-six reserves and the remaining cost at degree two. -/
theorem self_sixth_payments {H X d θ : ℝ} (hX : X ≤ 2.19) (hd : 0 ≤ d) (hd' : d ≤ 0.47)
    (hθ : 0 ≤ θ) (hH : 0.3818 + 0.03356 * d ≤ H) :
    let β : ℝ := 0.30
    let γ : ℝ := 0.02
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
    let h₄ := 12 * H + 3.50 - 0.95 * d
    let h₆ := 42 * H + 6.49 - 0.943 * d - 1
    0 < h₄ ∧ 0 < h₆ ∧ h₄ + 17 / h₆ ≤ 12 * H + 4.319 - 0.943 * d ∧
      101.5 / h₄ * P - QC 0.55 + 0.471 * d ≤
        max (10 * H - 5.65 + 101.5 * (0.098 * d + 0.036) / h₄ + 0.471 * d) 0 := by
  intro β γ a h₀ T G L J Dm QC P h₄ h₆
  have h4 : 7.82 < h₄ := by unfold h₄; linarith only [hH, hd']
  have h4p : 0 < h₄ := by linarith only [h4]
  have h6 : 0 < h₆ := by unfold h₆; linarith only [hH, hd]
  refine ⟨h4p, h6, ?_, ?_⟩
  · have h : 17 / h₆ ≤ 0.819 := by
      rw [div_le_iff₀ h6]
      unfold h₆
      linarith only [hH, hd]
    unfold h₄
    linarith only [h, hd]
  · have hc : 101.5 / h₄ * (0.146 + 0.056 * (X - 2)) ≤ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h4p]
      linarith only [hX, h4]
    have hq : 5.65 - 10 * H + 3 * θ ≤ QC 0.55 := by
      dsimp only [QC, Dm, G, T, J, L, h₀, a, γ, β]
      linarith only [hX, hθ]
    apply le_trans _ (le_max_left _ _)
    unfold P
    rw [mul_add, ← mul_assoc, div_mul_eq_mul_div]
    linarith only [hq, mul_le_mul_of_nonneg_right hc hθ]

end HarmonicMap
