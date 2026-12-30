module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair gains for the full stress trials

`main.tex` III.1.16, lines 8431–8449. In both rows of (JW), bound the
denominator and the affine function of the divided difference, then
compare the three coefficients of the resulting quadratic.
-/

public section

namespace HarmonicMap

private theorem stress_pair_denominator {X Y p q β B : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hp : 0 ≤ 0.60 + p) (hpq : p ≤ q) (hq : 0.60 + q ≤ B) (hβ : 0 ≤ β) :
    1 + (52.5 * β / 3.96) / 5 *
        (Y * (0.60 + q) ^ 2 / (X + 2 * Y) + X * (0.60 + p) ^ 2 / (Y + 2 * X)) ≤
      1 + (52.5 * β / 3.96) / 5 * (B ^ 2 * (2 / 3)) := by
  have hw : Y * B ^ 2 / (X + 2 * Y) + X * B ^ 2 / (Y + 2 * X) ≤ B ^ 2 * (2 / 3) := by
    field_simp
    linarith only [mul_nonneg (sq_nonneg B) (sq_nonneg (X - Y))]
  calc
    _ ≤ 1 + (52.5 * β / 3.96) / 5 *
        (Y * B ^ 2 / (X + 2 * Y) + X * B ^ 2 / (Y + 2 * X)) := by
      gcongr <;> linarith only [hp, hpq, hq]
    _ ≤ _ := by gcongr

private theorem stress_pair_affine {X Y p A K n b : ℝ} (hy : 0 < Y) (hxy : Y ≤ X)
    (hn : 0 ≤ n) (hp : b ≤ 0.60 + p) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hA' : A ≤ K) (hK : 0 ≤ 3 - 2 * K) :
    (1 - K / 15) * n + b * (3 - 2 * K) * (4 / 45) ≤
      n * (1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)))
        + (0.60 + p) * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X)) := by
  have hx := hy.trans_le hxy
  have h₁ : 1 - K / 15 ≤ 1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul (le_refl X) hA' hA hx.le, mul_nonneg hK (sub_nonneg.mpr hxy)]
  have h₂ : 4 / 45 ≤ (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (X - Y)]
  rw [mul_comm (1 - K / 15), mul_div_assoc ((0.60 + p) * (3 - 2 * A))]
  refine add_le_add (mul_le_mul_of_nonneg_left h₁ hn) ?_
  exact mul_le_mul (mul_le_mul hp (by linarith only [hA']) hK (hb.trans hp)) h₂
    (by norm_num) (mul_nonneg (hb.trans hp) (by linarith only [hK, hA']))

private theorem stress_pair_estimate {X Y p q A β K b B m c d : ℝ}
    (hy : 0 < Y) (hxy : Y ≤ X) (hpq : p ≤ q) (hA : 0 ≤ A)
    (hA' : A ≤ K) (hp : b ≤ 0.60 + p) (hq : 0.60 + q ≤ B)
    (hrow : 0 ≤ β ∧ 0 ≤ b ∧ 0 ≤ 3 - 2 * K ∧ 0 ≤ m ∧ 0 ≤ c ∧
      m ≤ 1 - K / 15 ∧ c ≤ b * (3 - 2 * K) * (4 / 45) ∧
      1 + (52.5 * β / 3.96) / 5 * (B ^ 2 * (2 / 3)) ≤ d) :
    let n := (q - p) * (X + Y) / (X - Y)
    let L := n * (1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)))
      + (0.60 + p) * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X))
    let D := 1 + (52.5 * β / 3.96) / 5 *
      (Y * (0.60 + q) ^ 2 / (X + 2 * Y) + X * (0.60 + p) ^ 2 / (Y + 2 * X))
    let R := 4 * X * Y / (X + Y) ^ 2
    R * (0.308 * (3 - 2 * K) ^ 2 / 3 / 9 + (245 * β / 12) * (m * n + c) ^ 2 / (4 * d)) ≤
      0.308 * (3 - 2 * A) ^ 2 / 3 * (X * Y / ((X + 2 * Y) * (Y + 2 * X)))
        + (245 * β / 12) * R * L ^ 2 / (4 * D) := by
  intro n L D R
  obtain ⟨hβ, hb, hK, hm, hc, hm', hc', hd⟩ := hrow
  have hx := hy.trans_le hxy
  have hn : 0 ≤ n := div_nonneg (mul_nonneg (sub_nonneg.mpr hpq) (by positivity))
    (sub_nonneg.mpr hxy)
  have hL : m * n + c ≤ L := (add_le_add (mul_le_mul_of_nonneg_right hm' hn) hc').trans
    (stress_pair_affine hy hxy hn hp hb hA hA' hK)
  have hD : 0 < D := by unfold D; positivity
  have hD' : D ≤ d := (stress_pair_denominator hx hy (hb.trans hp) hpq hq hβ).trans hd
  have hR : 0 ≤ R := by unfold R; positivity
  have hH : R / 9 ≤ X * Y / ((X + 2 * Y) * (Y + 2 * X)) := by
    unfold R
    field_simp
    linarith only [sq_nonneg (X - Y)]
  have hKA : 3 - 2 * K ≤ 3 - 2 * A := by linarith only [hA']
  calc
    _ = 0.308 * (3 - 2 * K) ^ 2 / 3 * (R / 9) +
        (245 * β / 12) * R * (m * n + c) ^ 2 / (4 * d) := by ring
    _ ≤ _ := by gcongr

/-- The lower polynomial in (JW) for each stress row, including equal axes. -/
theorem self_stress_pair {X Y p q A β C₀ C₁ C₂ : ℝ}
    (hy : 0 < Y) (hxy : Y ≤ X) (hpq : p ≤ q) (hA : 0 ≤ A)
    (hc : (β = 0.425 ∧ -0.015 ≤ p ∧ q ≤ 0.1575 ∧ A ≤ 0.356 ∧
            C₀ = 0.080 ∧ C₁ = 0.350 ∧ C₂ = 1.438) ∨
          (β = 0.48 ∧ -0.020 ≤ p ∧ q ≤ 0.108 ∧ A ≤ 0.155 ∧
            C₀ = 0.113 ∧ C₁ = 0.46 ∧ C₂ = 1.67)) :
    let n := (q - p) * (X + Y) / (X - Y)
    let L := n * (1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)))
      + (0.60 + p) * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X))
    let D := 1 + (52.5 * β / 3.96) / 5 *
      (Y * (0.60 + q) ^ 2 / (X + 2 * Y) + X * (0.60 + p) ^ 2 / (Y + 2 * X))
    let R := 4 * X * Y / (X + Y) ^ 2
    R * (C₀ + C₁ * n + C₂ * n ^ 2) ≤
      0.308 * (3 - 2 * A) ^ 2 / 3 * (X * Y / ((X + 2 * Y) * (Y + 2 * X)))
        + (245 * β / 12) * R * L ^ 2 / (4 * D) := by
  intro n L D R
  have hx := hy.trans_le hxy
  have hn : 0 ≤ n := div_nonneg (mul_nonneg (sub_nonneg.mpr hpq) (by positivity))
    (sub_nonneg.mpr hxy)
  have hR : 0 ≤ R := by unfold R; positivity
  rcases hc with ⟨rfl, hp, hq, hK, rfl, rfl, rfl⟩ | ⟨rfl, hp, hq, hK, rfl, rfl, rfl⟩
  · refine le_trans ?_ (stress_pair_estimate (β := 0.425) (b := 0.585) (B := 0.7575)
      (m := 0.976) (c := 0.1189) (d := 1.432) hy hxy hpq hA hK
      (by linarith only [hp]) (by linarith only [hq]) (by norm_num))
    apply mul_le_mul_of_nonneg_left _ hR
    change _ ≤ 0.308 * (3 - 2 * 0.356) ^ 2 / 3 / 9 +
      (245 * 0.425 / 12) * (0.976 * n + 0.1189) ^ 2 / (4 * 1.432)
    ring_nf
    linarith only [hn, sq_nonneg n]
  · refine le_trans ?_ (stress_pair_estimate (β := 0.48) (b := 0.58) (B := 0.708)
      (m := 0.989) (c := 0.138) (d := 1.426) hy hxy hpq hA hK
      (by linarith only [hp]) (by linarith only [hq]) (by norm_num))
    apply mul_le_mul_of_nonneg_left _ hR
    change _ ≤ 0.308 * (3 - 2 * 0.155) ^ 2 / 3 / 9 +
      (245 * 0.48 / 12) * (0.989 * n + 0.138) ^ 2 / (4 * 1.426)
    ring_nf
    linarith only [hn, sq_nonneg n]

end HarmonicMap
