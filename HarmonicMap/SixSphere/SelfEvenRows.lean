module

public import HarmonicMap.SixSphere.SelfRowConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The degree-two and degree-four payments in the first two rows

III.1.8, `main.tex` lines 6231–6271. Retain the positive part in (22)
until after the degree-two product estimate has been applied.
-/

public section

namespace HarmonicMap

private theorem self_quadratic_payment {P h p c q θ Q : ℝ}
    (hh : 0 < h) (hθ : 0 ≤ θ) (hc : 0.20 * p ≤ c * h) (hq : -q + c * θ ≤ Q) :
    p / h * (P + 0.20 * θ) - Q ≤ max (q + p * P / h) 0 := by
  have hle : p / h * 0.20 ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh, mul_comm]
    exact hc
  apply le_trans _ (le_max_left _ _)
  rw [mul_add, ← mul_assoc, div_mul_eq_mul_div]
  linarith only [mul_le_mul_of_nonneg_right hle hθ, hq]

/-- Exact scalar costs in the first two rows. The four and six subscripts
refer to the diagonal entries reserved for the two adjacent products. -/
theorem self_even_rows (β γ : ℝ) {H X d θ : ℝ} (hX : X ≤ 2.963) (hd : 0 ≤ d)
    (hd' : d ≤ 1.51) (hθ : 0 ≤ θ) :
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let J := 18 * β * h₀
    let W := 52.5 * L + 16 * G + 135 / 11 * Q
    let QC := 8 * (0.3 + γ) - 10 * H + 8 * G + J + L * (36.25 + 100 / 18 - 5 * X / 3)
      - 4 / 11 * (1 - θ) * (9 + 65 * γ / 11 + 8 * G + J + L * (36.25 + 12.5 / 18))
      - (G * 1.2 + 4 * J / 9 - 5 * L / 9) * θ
    let P := 0.098 * d + 0.036
    (β = 0.30 → γ = 0.02 → 0.3818 + G * d / 18 ≤ H →
      let h₄ := 12 * H + 2.04 - 0.242 * d
      let h₆ := 42 * H + 4.72 - 0.242 * d
      0 < h₄ ∧ 0 < h₆ ∧ h₄ + 31.1 / h₆ ≤ 12 * H + 3.54 - 0.242 * d ∧
      101.5 / h₄ * (P + 0.20 * θ) - QC ≤ max (10 * H - 5.53 + 101.5 * P / h₄) 0 ∧
      W ^ 2 * (0.024 * d) / (4 * 3) ≤ 0.845 * d) ∧
    (β = 0.42 → γ = 0.08 → 1.4 * 0.3818 + G * d / 18 ≤ H →
      let h₄ := 12 * H + 4.15 - 0.48 * d
      let h₆ := 42 * H + 9.16 - 0.29 * d
      0 < h₄ ∧ 0 < h₆ ∧ h₄ + 51.7 / h₆ ≤ 12 * H + 5.80 - 0.29 * d ∧
      166 / h₄ * (P + 0.20 * θ) - QC ≤ max (10 * H - 7.73 + 166 * P / h₄) 0 ∧
      W ^ 2 * (0.022 * d) / (4 * 3.6) ≤ 1.02 * d) := by
  intro a h₀ T Q G L J W QC P
  constructor
  · rintro rfl rfl hH h₄ h₆
    have hG : 0.60412 < G ∧ G < 0.60413 := by norm_num [G, T, h₀, a]
    have h4 : 6.62 ≤ h₄ := by
      unfold h₄
      linarith only [hH, hd, mul_le_mul_of_nonneg_right hG.1.le hd]
    have h6 : 20.75 ≤ h₆ := by
      unfold h₆
      linarith only [hH, hd, mul_le_mul_of_nonneg_right hG.1.le hd]
    have h4' : 0 < h₄ := by linarith only [h4]
    have h6' : 0 < h₆ := by linarith only [h6]
    refine ⟨h4', h6', ?_, ?_, ?_⟩
    · have hc : 31.1 / h₆ ≤ 1.50 := (div_le_iff₀ h6').mpr (by linarith only [h6])
      unfold h₄
      linarith only [hc]
    · apply self_quadratic_payment (q := (10 * H - 5.53)) (c := 6.26 - 1.2 * G) h4' hθ
        (by linarith only [h4, mul_le_mul_of_nonneg_right hG.2.le h4'.le])
      dsimp only [QC, J, L, h₀, G, T, a]
      linarith only [hθ, hX]
    · dsimp only [W, Q, L, G, T, h₀, a]
      rw [div_le_iff₀ (by norm_num)]
      linarith only [hd]
  · rintro rfl rfl hH h₄ h₆
    have hG : 0.71595 < G ∧ G < 0.71596 := by norm_num [G, T, h₀, a]
    have h4 : 10.55 ≤ h₄ := by
      unfold h₄
      linarith only [hH, hd', mul_le_mul_of_nonneg_right hG.1.le hd]
    have h6 : 31.6 ≤ h₆ := by
      unfold h₆
      linarith only [hH, hd, mul_le_mul_of_nonneg_right hG.1.le hd]
    have h4' : 0 < h₄ := by linarith only [h4]
    have h6' : 0 < h₆ := by linarith only [h6]
    refine ⟨h4', h6', ?_, ?_, ?_⟩
    · have hc : 51.7 / h₆ ≤ 1.65 := (div_le_iff₀ h6').mpr (by linarith only [h6])
      unfold h₄
      linarith only [hc, hd]
    · apply self_quadratic_payment (q := (10 * H - 7.73)) (c := 7.17 - 1.2 * G) h4' hθ
        (by linarith only [h4, mul_le_mul_of_nonneg_right hG.2.le h4'.le])
      dsimp only [QC, J, L, h₀, G, T, a]
      linarith only [hθ, hX]
    · dsimp only [W, Q, L, G, T, h₀, a]
      rw [div_le_iff₀ (by norm_num)]
      linarith only [hd]

end HarmonicMap
