module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The diagonal increment in one direction

III.1.13, `main.tex` lines 7598–7673, (ZA) and (ZB). Keep the factor
of excess energy on both sides. The two choices of coefficients cover
the ordinary current estimate and the vanishing single-axis current.
-/

public section

namespace HarmonicMap

/-- A lower bound for the factor in the projected trace. -/
theorem self_z_factor {s t r : ℝ} (hp : 0 < 13.5 - 4 * t)
    (hr : 1 - s = t * r) (hr' : r ≤ 8 / 27) :
    1 + t * (8 / 27 - r) ≤ 13.5 * s / (13.5 - 4 * t) := by
  rw [le_div_iff₀ hp]
  linarith only [hr, mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hr')]

/-- The contribution of one axis after the even exterior product restores
part of the first and third projections. -/
theorem self_za_row {s t r q E X i j I₁ I₃ Y G W δ A B : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (hq : 0 ≤ q) (hE : 0 ≤ E)
    (hr : 1 - s = t * r) (hr' : r ≤ 1 / 18 + 5 * q / 9 + 4 * E / 3)
    (hD : 1 + t * (8 / 27 - r) ≤ 13.5 * s / (13.5 - 4 * t))
    (hX : 0 ≤ X) (hi : 0 ≤ i) (hj : 0 ≤ j) (hj' : j ≤ 0.22 * i)
    (hXi : X * i ≤ i) (h₁ : 0 ≤ I₁) (h₃ : 0 ≤ I₃)
    (hY : Y ≤ s * X / 7 + (1 - s))
    (hG : G ≤ 1 / 7 + t / 2 + 5 * (s * X) / 7 + 20 * I₁ - 25 * I₃)
    (hW : W ≤ -(s * X) / 7 + t * (7 * q + 4 * (1 + 6 * E) / 9 - 32 * q / 9))
    (hcase : (δ = 4.5 * (391 / 261) - 5 ∧ A = 1.631 ∧ B = 1.435) ∨
      (δ = 0 ∧ A = 1.731 ∧ B = 1.13)) :
    let k : ℝ := 391 / 261
    let R := 13.5 * (1 + k) / 7
    let ρ := 2.25 * 0.42 * k
    let H := 2.25 * k ^ 2
    let a' := 0.4 * (2 * ρ * i + H * j)
    let d₀ := 13.5 * s / (13.5 - 4 * t)
    s * (1.14 * (1 - X) * i - (2.489 + A * X) * j) +
      t * (0.230 * i - B * j - (4 * i + 2.4 * j) * q - (9.62 * i + 1.86 * j) * E) +
      a' * (-17.3 * I₁ + 27.7 * I₃) ≤
      0.4 * (2 * (R * d₀ * i - i * (0.58 * (5.5 + 5 * Y) + ρ * G)) -
        j * (5.5 + 5 * Y + H * G) - δ * (j * W)) + 4.5 * i * (I₁ + I₃) := by
  intro k R ρ H a' d₀
  let y := s * X / 7 + (1 - s)
  let g := 1 / 7 + t / 2 + 5 * (s * X) / 7
  let w := -(s * X) / 7 + t * (7 * q + 4 * (1 + 6 * E) / 9 - 32 * q / 9)
  have hδ : 0 ≤ δ := by
    rcases hcase with h | h
    · rw [h.1]
      norm_num
    · exact h.1.ge
  have hpay : 2.7 * a' ≤ 4.5 * i := by
    unfold a' ρ H k
    linarith only [hj', hi]
  refine le_trans (b := 0.4 * (2 * (R * (1 + t * (8 / 27 - r)) * i -
    i * (0.58 * (5.5 + 5 * y) + ρ * g)) - j * (5.5 + 5 * y + H * g) - δ * (j * w)) +
    a' * (-17.3 * I₁ + 27.7 * I₃)) ?_ ?_
  · apply add_le_add_left
    have h0 := mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ 1.14 * i - 2.489 * j by
      linarith only [hj', hi])
    have h1 := mul_nonneg hs (sub_nonneg.mpr hXi)
    have h2 := mul_nonneg hs (mul_nonneg hX hj)
    have h3 := mul_nonneg hs hj
    have h4 := mul_le_mul_of_nonneg_left hr' (mul_nonneg ht hi)
    have h5 := mul_le_mul_of_nonneg_left hr' (mul_nonneg ht hj)
    have h6 := mul_le_mul_of_nonneg_left hj' (mul_nonneg ht hq)
    have h7 := mul_le_mul_of_nonneg_left hj' (mul_nonneg ht hE)
    unfold R ρ H k y g w
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      linarith only [h0, h1, h2, h3, h4, h5, h6, h7, congrArg (· * i) hr,
        congrArg (· * j) hr, mul_nonneg ht hi, mul_nonneg ht hj,
        mul_nonneg (mul_nonneg ht hi) hq, mul_nonneg (mul_nonneg ht hi) hE,
        mul_nonneg (mul_nonneg ht hj) hq, mul_nonneg (mul_nonneg ht hj) hE]
  · unfold a' d₀ R ρ H k y g w
    unfold a' ρ H k at hpay
    linarith only [mul_le_mul_of_nonneg_right hD hi, mul_le_mul_of_nonneg_right hY hi,
      mul_le_mul_of_nonneg_right hY hj, mul_le_mul_of_nonneg_right hG hi,
      mul_le_mul_of_nonneg_right hG hj, mul_le_mul_of_nonneg_left hW (mul_nonneg hδ hj),
      mul_le_mul_of_nonneg_right hpay (add_nonneg h₁ h₃)]

end HarmonicMap
