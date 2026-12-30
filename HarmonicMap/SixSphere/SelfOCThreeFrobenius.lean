module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Frobenius bound for the six angular pairings

III.5E.1 of `main.tex`. Transfer the ratios of the three exceptional
weights to the coefficients, then apply Cauchy–Schwarz to the six
entries. The three omitted products of squared norms are nonnegative.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem oc_three_add {k u v A B C D : ℝ} (hk : 0 ≤ k)
    (hu : 0 ≤ A ∧ 0 ≤ B ∧ k * u ^ 2 ≤ A * B)
    (hv : 0 ≤ C ∧ 0 ≤ D ∧ k * v ^ 2 ≤ C * D) :
    0 ≤ A + C ∧ 0 ≤ B + D ∧ k * (u + v) ^ 2 ≤ (A + C) * (B + D) := by
  obtain ⟨ha, hb, h₁⟩ := hu
  obtain ⟨hc, hd, h₂⟩ := hv
  have ht : (k * u * v) ^ 2 ≤ A * D * (C * B) := by
    calc
      _ = k * u ^ 2 * (k * v ^ 2) := by ring
      _ ≤ A * B * (C * D) := mul_le_mul h₁ h₂ (by positivity) (by positivity)
      _ = _ := by ring
  have h := two_mul_le_add_of_sq_le_mul (mul_nonneg ha hd) (mul_nonneg hc hb) ht
  exact ⟨add_nonneg ha hc, add_nonneg hb hd, by linarith only [h₁, h₂, h]⟩

private theorem oc_three_entry {k R L W : ℝ} (a : ℝ) (x y : E)
    (hk : 0 ≤ k) (hl : 0 < L) (hw : 0 < W) (hr : k ≤ R * L * W) :
    0 ≤ R * a ^ 2 ∧ 0 ≤ L * ‖x‖ ^ 2 * (W * ‖y‖ ^ 2) ∧
      k * (a * ⟪x, y⟫) ^ 2 ≤ R * a ^ 2 * (L * ‖x‖ ^ 2 * (W * ‖y‖ ^ 2)) := by
  have hR : 0 ≤ R := by
    rw [mul_assoc] at hr
    exact nonneg_of_mul_nonneg_left (hk.trans hr) (mul_pos hl hw)
  refine ⟨by positivity, by positivity, ?_⟩
  have hxy : ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [sq]
    simpa only [real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le x y
  rw [mul_pow]
  refine (mul_le_mul hr (mul_le_mul_of_nonneg_left hxy (sq_nonneg a))
    (by positivity) (hk.trans hr)).trans_eq ?_
  ring

/-- Frobenius bound for the six entries with input weights LA, LH and output weights WA, WN, WY. -/
theorem self_oc_three_frobenius (a b d c e f : ℝ) (x y : Fin 3 → E)
    {LA LH WA WN WY RA RN Rh : ℝ}
    (hLA : 0 < LA) (hLH : 0 < LH) (hWA : 0 < WA) (hWN : 0 < WN) (hWY : 0 < WY)
    (hA : WY ≤ RA * WA) (hN : WY ≤ RN * WN) (hh : LA ≤ Rh * LH) :
    WY * LA * (a * ⟪x 0, y 0⟫ + b * ⟪x 0, y 1⟫ + d * ⟪x 0, y 2⟫ +
      c * ⟪x 1, y 1⟫ + e * ⟪x 1, y 2⟫ + f * ⟪x 2, y 2⟫) ^ 2 ≤
      (RA * a ^ 2 + RN * (b ^ 2 + c ^ 2) + d ^ 2 + e ^ 2 + Rh * f ^ 2) *
        (LA * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) + LH * ‖x 2‖ ^ 2) *
        (WA * ‖y 0‖ ^ 2 + WN * ‖y 1‖ ^ 2 + WY * ‖y 2‖ ^ 2) := by
  have hk := (mul_pos hWY hLA).le
  have ha : WY * LA ≤ RA * LA * WA := by
    rw [mul_right_comm RA]
    exact mul_le_mul_of_nonneg_right hA hLA.le
  have hn : WY * LA ≤ RN * LA * WN := by
    rw [mul_right_comm RN]
    exact mul_le_mul_of_nonneg_right hN hLA.le
  have hy : WY * LA ≤ 1 * LA * WY := by rw [one_mul, mul_comm]
  have hf : WY * LA ≤ Rh * LH * WY := by
    rw [mul_comm WY]
    exact mul_le_mul_of_nonneg_right hh hWY.le
  have ab := oc_three_add hk (oc_three_entry a (x 0) (y 0) hk hLA hWA ha)
    (oc_three_entry b (x 0) (y 1) hk hLA hWN hn)
  have abd := oc_three_add hk ab (oc_three_entry d (x 0) (y 2) hk hLA hWY hy)
  have abdc := oc_three_add hk abd (oc_three_entry c (x 1) (y 1) hk hLA hWN hn)
  have abdce := oc_three_add hk abdc (oc_three_entry e (x 1) (y 2) hk hLA hWY hy)
  have h := oc_three_add hk abdce (oc_three_entry f (x 2) (y 2) hk hLH hWY hf)
  have heq : RA * a ^ 2 + RN * (b ^ 2 + c ^ 2) + d ^ 2 + e ^ 2 + Rh * f ^ 2 =
      RA * a ^ 2 + RN * b ^ 2 + 1 * d ^ 2 + RN * c ^ 2 + 1 * e ^ 2 + Rh * f ^ 2 := by ring
  rw [heq, mul_assoc _ (LA * _ + LH * _)]
  refine h.2.2.trans (mul_le_mul_of_nonneg_left ?_ h.1)
  have h₁ : 0 ≤ LA * ‖x 1‖ ^ 2 * (WA * ‖y 0‖ ^ 2) := by positivity
  have h₂ : 0 ≤ LH * ‖x 2‖ ^ 2 * (WA * ‖y 0‖ ^ 2 + WN * ‖y 1‖ ^ 2) := by positivity
  linarith only [h₁, h₂]

end HarmonicMap
