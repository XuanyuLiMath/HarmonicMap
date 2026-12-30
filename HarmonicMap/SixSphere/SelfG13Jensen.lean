module

public import HarmonicMap.SixSphere.SelfStressJensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Averaging the six sharp pair contributions

III.1.21, `main.tex` lines 9355–9369. Reuse the constant term of (RE).
Both additional moments are quadratic-over-linear functions and admit
an exact square remainder at the mean.
-/

open Finset

public section

namespace HarmonicMap

private theorem thirteen_jensen_fraction {x : Fin 6 → ℝ} {l y a : ℝ}
    (hl : 0 < l) (hy : l ≤ y) (hx : ∀ i, l ≤ x i)
    (hsum : ∑ i, x i = 6 * y) (ha : 0 ≤ a) :
    6 * ((y - l) ^ 2 / (y + a)) ≤ ∑ i, (x i - l) ^ 2 / (x i + a) := by
  have h (i) : (y - l) ^ 2 / (y + a) +
      (1 - (l + a) ^ 2 / (y + a) ^ 2) * (x i - y) ≤
      (x i - l) ^ 2 / (x i + a) := by
    have hxi := hl.trans_le (hx i)
    have hy0 := hl.trans_le hy
    apply sub_nonneg.mp
    calc
      0 ≤ (l + a) ^ 2 * (x i - y) ^ 2 / ((x i + a) * (y + a) ^ 2) := by positivity
      _ = _ := by field_simp; ring
  have H := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib] at H
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    hsum, sub_self, mul_zero, add_zero] using H

private theorem thirteen_jensen_expand {x l : ℝ} (hx : 0 < x) (hl : 0 < l) :
    let n := 0.03 * (1 / x + 1 / l)
    (x - l) ^ 2 / 49 * (4 * x * l / (x + l) ^ 2) * (0.090 + 0.419 * n + 1.72 * n ^ 2) =
      0.090 / 49 * ((x - l) ^ 2 * (4 * x * l / (x + l) ^ 2)) +
      (0.419 * 4 * 0.03 / 49) * ((x - l) ^ 2 / (x + l)) +
      (1.72 * 4 * 0.03 ^ 2 / (49 * l)) * ((x - l) ^ 2 / (x + 0)) := by
  dsimp only
  rw [add_zero]
  field_simp
  ring

/-- Jensen's inequality for all three terms of the seventh-axis gain. -/
theorem self_g_thirteen_jensen {x : Fin 6 → ℝ} {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1)
    (hx : ∀ i, l ≤ x i) (hsum : ∑ i, x i = 7 - l) :
    let y := (7 - l) / 6
    let n := fun a : ℝ => 0.03 * (1 / a + 1 / l)
    (1 - l) ^ 2 / 6 * (4 * y * l / (y + l) ^ 2) *
      (0.090 + 0.419 * n y + 1.72 * n y ^ 2) ≤
      ∑ i, (x i - l) ^ 2 / 49 * (4 * x i * l / (x i + l) ^ 2) *
        (0.090 + 0.419 * n (x i) + 1.72 * n (x i) ^ 2) := by
  intro y n
  have hy : l ≤ y := by unfold y; linarith only [hl']
  have hs : ∑ i, x i = 6 * y := by unfold y; linarith only [hsum]
  have h₀ := self_stress_jensen hl.le hy hx (by simpa only [Nat.cast_ofNat] using hs)
  rw [Nat.cast_ofNat] at h₀
  have h₁ := thirteen_jensen_fraction hl hy hx hs hl.le
  have h₂ := thirteen_jensen_fraction hl hy hx hs (le_refl 0)
  have he : (1 - l) ^ 2 / 6 = 6 * ((y - l) ^ 2 / 49) := by unfold y; ring
  rw [he, mul_assoc 6, mul_assoc 6]
  unfold n
  rw [thirteen_jensen_expand (hl.trans_le hy) hl]
  simp_rw [fun i => thirteen_jensen_expand (hl.trans_le (hx i)) hl]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  linarith only [h₀, h₁, mul_le_mul_of_nonneg_left h₂
    (by positivity : (0 : ℝ) ≤ 1.72 * 4 * 0.03 ^ 2 / (49 * l))]

end HarmonicMap
