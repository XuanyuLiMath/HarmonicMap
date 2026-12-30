module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The weak mean form in (FI11)

III.7A.2 of `main.tex`. The difference of the two sides is affine in
the parameters g and d. Check its four corner forms in each column,
keeping the exact mixed coefficient and allowing either sign of the error.
-/

public section

namespace HarmonicMap

private theorem mw_positive (B V a b c e : ℝ)
    (h : 0 < a ∧ (|c| + e) ^ 2 ≤ 4 * a * b) :
    0 ≤ a * B ^ 2 + b * V ^ 2 + c * B * V - e * |B * V| := by
  have hq : (|c| + e) * |B * V| ≤ a * B ^ 2 + b * V ^ 2 := by
    apply le_of_mul_le_mul_left _ h.1
    have hs := sq_nonneg (2 * a * |B| - (|c| + e) * |V|)
    rw [sub_sq, mul_pow _ |B|, mul_pow _ |V|, sq_abs, sq_abs] at hs
    rw [abs_mul]
    linarith only [hs, mul_le_mul_of_nonneg_right h.2 (sq_nonneg V)]
  have hc := neg_le_abs (c * (B * V))
  rw [abs_mul c] at hc
  linarith only [hc, hq]

private theorem mw_line {a b x r : ℝ} (hx : 0 ≤ x) (hx' : x ≤ r)
    (hl : 0 ≤ a + b * 0) (hr : 0 ≤ a + b * r) : 0 ≤ a + b * x := by
  rcases le_total 0 b with hb | hb
  · linarith only [hl, mul_nonneg hb hx]
  · linarith only [hr, mul_le_mul_of_nonpos_left hx' hb]

private theorem mw_affine {a b c g d r : ℝ} (hg : 0 ≤ g) (hg' : g ≤ r)
    (hd : 0 ≤ d) (hd' : d ≤ 0.478 + 0.202 * g)
    (h₁ : 0 ≤ a + b * 0 + c * 0) (h₂ : 0 ≤ a + b * r + c * 0)
    (h₃ : 0 ≤ a + b * 0 + c * (0.478 + 0.202 * 0))
    (h₄ : 0 ≤ a + b * r + c * (0.478 + 0.202 * r)) :
    0 ≤ a + b * g + c * d := by
  apply mw_line hd hd'
  · simpa only [mul_zero, add_zero] using
      mw_line (a := a) (b := b) hg hg' (by linarith only [h₁]) (by linarith only [h₂])
  · have he := mw_line (a := a + 0.478 * c) (b := b + 0.202 * c) hg hg'
      (by linarith only [h₃]) (by linarith only [h₄])
    linarith only [he]

/-- All three choices of the weak mean coefficients in (FI11) are admissible. -/
theorem self_mw_form (B V g d c₁ c₂ : ℝ) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (hd' : d ≤ 0.478 + 0.202 * g)
    (h : (g ≤ 0.50 ∧ c₁ = 0.046 ∧ c₂ = 0.090) ∨
      (g ≤ 1 ∧ c₁ = 0.048 ∧ c₂ = 0.066) ∨
      (g ≤ 5 / 3 ∧ c₁ = 0.044 ∧ c₂ = 0.052)) :
    let μ := V - 0.2 * B
    (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857 * (c₁ * g + c₂ * d) ≤
      0.005 * B ^ 2 + 15.43 * V ^ 2 +
      (g * (0.5837 * B ^ 2 - 1.855 * B * V + 1.73 * V ^ 2) - 0.0002 * g * |B * V|) +
      d * (0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14) := by
  intro μ
  let R := (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857
  let K := 0.005 * B ^ 2 + 15.43 * V ^ 2
  let G := 0.5837 * B ^ 2 - 1.855 * B * V + 1.73 * V ^ 2 - 0.0002 * |B * V|
  let D := 0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14
  have corner (x y u v : ℝ) :
      let q := (u * x + v * y) / 0.03857
      let a := 0.005 + 0.5837 * x + (0.9 + 3.38 * 0.04 + 23 * 0.2 / 14) * y - 0.41 * q
      let b := 15.43 + 1.73 * x + 3.38 * y - 6.5 * q
      let c := -1.855 * x - (3.38 * 0.4 + 23 / 14) * y + 2.6 * q
      0 < a ∧ (|c| + 0.0002 * x) ^ 2 ≤ 4 * a * b →
        0 ≤ K + (G - R * u) * x + (D - R * v) * y := by
    intro q a b c hq
    have he := mw_positive B V a b c (0.0002 * x) hq
    unfold a b c q at he
    unfold K G D R μ
    simp only [div_eq_mul_inv] at he ⊢
    linarith only [he]
  have hf : 0 ≤ K + (G - R * c₁) * g + (D - R * c₂) * d := by
    rcases h with ⟨hg', rfl, rfl⟩ | ⟨hg', rfl, rfl⟩ | ⟨hg', rfl, rfl⟩
    all_goals apply mw_affine hg hg' hd hd'
    all_goals apply corner
    all_goals norm_num
  unfold K G D R at hf
  linarith only [hf]

end HarmonicMap
