module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A signed diagonal row in the centered variation

III.1.14, `main.tex` lines 7900–7958. Split according to the sign
before using the gradient estimate. Keep the residual in the component
mass separate so it can be summed over the seven axes.
-/

public section

namespace HarmonicMap

private theorem centered_gradient {s X t S T I₁ I₃ G : ℝ}
    (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hp : 0 ≤ S → T ≤ 0.10 * S) (hn : S < 0 → T ≤ 0.026 * (-S))
    (hl : S < 0 → 1 ≤ s * X)
    (h₁ : 0 ≤ I₁) (h₃ : 0 ≤ I₃) (hlo : s * X - 1 / 7 ≤ G)
    (hhi : G ≤ 1 / 7 + t / 2 + 5 * (s * X) / 7 + 20 * I₁ - 25 * I₃) :
    let k : ℝ := 391 / 261
    let ρ := 2.25 * 0.42 * k
    let H := 2.25 * k ^ 2
    let a := 0.4 * (2 * ρ * S + H * T)
    let G₀ := 1 / 7 + t / 2 + 5 * (s * X) / 7
    max a 0 * (-13.8 * I₁ + 31.2 * I₃) +
        max (-S) 0 * (0.308 * (s * X - 1) - 0.567 * t) ≤
      -(a * (G - G₀)) + 12.18 * 0.69 * max S 0 * (I₁ + I₃) := by
  intro k ρ H a G₀
  rcases le_or_gt 0 S with h | h
  · have ha : 0 ≤ a := by unfold a ρ H k; positivity
    have hpay : 6.2 * a ≤ 12.18 * 0.69 * S := by
      unfold a ρ H k
      linarith only [hp h, h]
    rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr h), max_eq_left h]
    unfold G₀
    linarith only [mul_le_mul_of_nonneg_left hhi ha,
      mul_le_mul_of_nonneg_right hpay (add_nonneg h₁ h₃)]
  · have ha : 0.308 * (-S) ≤ 2 / 7 * (-a) := by
      unfold a ρ H k
      linarith only [hn h, h]
    have ha' : -a ≤ 2 * 0.567 * (-S) := by
      unfold a ρ H k
      linarith only [hT, h]
    have han : a ≤ 0 := by linarith only [h, ha]
    rw [max_eq_right han, max_eq_left (neg_nonneg.mpr h.le), max_eq_right h.le]
    unfold G₀
    linarith only [mul_le_mul_of_nonpos_left hlo han,
      mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (hl h)), mul_le_mul_of_nonneg_right ha' ht]

/-- The signed version of (ZA), including the positive entries of the
even exterior-product estimate. The coefficient `m` bounds every `Sᵢ`. -/
theorem self_centered_row {s X t q E S T I₁ I₃ Y G J m : ℝ}
    (hs : 0 ≤ s) (hx : 0 ≤ X) (ht : 0 ≤ t) (hT : 0 ≤ T)
    (hp : 0 ≤ S → T ≤ 0.10 * S) (hn : S < 0 → T ≤ 0.026 * (-S))
    (hl : S < 0 → 1 ≤ s * X) (hm : S ≤ m)
    (h₁ : 0 ≤ I₁) (h₃ : 0 ≤ I₃) (hlo : s * X - 1 / 7 ≤ G)
    (hhi : G ≤ 1 / 7 + t / 2 + 5 * (s * X) / 7 + 20 * I₁ - 25 * I₃)
    (hY : s * X / 7 ≤ Y) (hY' : Y ≤ s * X / 7 + (1 - s))
    (hJ : J ≤ -(s * X) / 7 + t * (7 * q + 4 * (1 + 6 * E) / 9 - 32 * q / 9)) :
    let k : ℝ := 391 / 261
    let R := 13.5 * (1 + k) / 7
    let ρ := 2.25 * 0.42 * k
    let H := 2.25 * k ^ 2
    let δ := 4.5 * k - 5
    let a := 0.4 * (2 * ρ * S + H * T)
    let c := 4 * (0.58 + ρ) / 7
    max a 0 * (-13.8 * I₁ + 31.2 * I₃) +
      max (-S) 0 * (0.308 * s * (X - 1) - 0.308 * (1 - s) - 0.567 * t) +
      c * ((1 - s * X) * S) - (0.8 * R + 0.4 * ρ * t) * S -
      2.32 * m * (Y - s * X / 7) -
      s * (2.489 * T + 11.42 / 7 * (X * T)) -
      (4.489 * (1 - s) + 1.011 * t +
        0.4 * δ * t * (7 * q + 4 * (1 + 6 * E) / 9 - 32 * q / 9)) * T ≤
      0.4 * (-(2 * S * (0.58 * (5.5 + 5 * Y) + ρ * G)) -
        T * (5.5 + 5 * Y + H * G) - δ * (T * J)) +
      12.18 * 0.69 * max S 0 * (I₁ + I₃) := by
  intro k R ρ H δ a c
  have hg := centered_gradient ht hT hp hn hl h₁ h₃ hlo hhi
  dsimp only at hg
  unfold a c R ρ H δ k
  linarith only [hg, hT, mul_nonneg (mul_nonneg hs hx) hT, mul_nonneg ht hT,
    mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hY), mul_le_mul_of_nonneg_left hY' hT,
    mul_le_mul_of_nonneg_left hJ hT]

end HarmonicMap
