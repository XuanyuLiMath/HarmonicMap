module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pair estimates for the centered diagonal trial

`main.tex` III.1.14, lines 8017–8035. All pairs contribute the first
term of (JW). Among the first six axes the projected square gives
an additional quadratic in the divided difference.
-/

public section

namespace HarmonicMap

/-- The first term of (JW) for every pair, including the last axis. -/
theorem self_centered_baseline {X Y A : ℝ} (hy : 0 ≤ Y) (hxy : Y ≤ X)
    (_hA : 0 ≤ A) (hA' : A ≤ 0.397) :
    let R := 4 * X * Y / (X + Y) ^ 2
    0.055 * R ≤ 0.308 * (3 - 2 * A) ^ 2 / 3 * (X * Y / ((X + 2 * Y) * (Y + 2 * X))) := by
  intro R
  rcases (hy.trans hxy).eq_or_lt with h | hx
  · simp [R, ← h]
  have hR : 0 ≤ R := by unfold R; positivity
  have hH : R / 9 ≤ X * Y / ((X + 2 * Y) * (Y + 2 * X)) := by
    unfold R
    field_simp
    linarith only [mul_nonneg hy (sq_nonneg (X - Y))]
  have hB : 2.206 ≤ 3 - 2 * A := by linarith only [hA']
  calc
    _ ≤ 0.308 * 2.206 ^ 2 / 3 * (R / 9) := by linarith only [hR]
    _ ≤ _ := by gcongr

private theorem centered_pair_quadratic {n L D R : ℝ} (hn : 0 ≤ n) (hR : 0 ≤ R)
    (hL : 0.9735 * n + 0.1086 ≤ L) (hD : 0 < D) (hD' : D ≤ 1.328) :
    R * (0.018 + 0.324 * n + 1.45 * n ^ 2) ≤
      (245 * 0.4 / 12) * R * L ^ 2 / (4 * D) := by
  calc
    _ ≤ R * ((245 * 0.4 / 12) * (0.9735 * n + 0.1086) ^ 2 / (4 * 1.328)) := by
      apply mul_le_mul_of_nonneg_left _ hR
      ring_nf
      linarith only [hn, sq_nonneg n]
    _ = (245 * 0.4 / 12) * R * (0.9735 * n + 0.1086) ^ 2 / (4 * 1.328) := by ring
    _ ≤ _ := by gcongr

private theorem centered_pair_denominator {X Y p q : ℝ} (hx : 0 < X) (hy : 0 ≤ Y)
    (hp : -0.026 ≤ p) (hpq : p ≤ q) (hq : q ≤ 0.10) :
    1 + (52.5 * 0.4 / 3.96) / 5 *
      (Y * (0.58 + q) ^ 2 / (X + 2 * Y) + X * (0.58 + p) ^ 2 / (Y + 2 * X)) ≤ 1.328 := by
  have hw : Y * 0.68 ^ 2 / (X + 2 * Y) + X * 0.68 ^ 2 / (Y + 2 * X) ≤ 0.68 ^ 2 * (2 / 3) := by
    field_simp
    linarith only [sq_nonneg (X - Y)]
  calc
    _ ≤ 1 + (52.5 * 0.4 / 3.96) / 5 *
        (Y * 0.68 ^ 2 / (X + 2 * Y) + X * 0.68 ^ 2 / (Y + 2 * X)) := by
      gcongr <;> linarith only [hp, hpq, hq]
    _ ≤ _ := by linarith only [hw]

/-- The additional projected square in (JW) for a pair among the first
six axes, allowing equal axes and signed corrections. -/
theorem self_centered_pair {X Y p q A : ℝ} (hy : 0 ≤ Y) (hxy : Y ≤ X)
    (hp : -0.026 ≤ p) (hpq : p ≤ q) (hq : q ≤ 0.10) (hA : 0 ≤ A) (hA' : A ≤ 0.397) :
    let n := (q - p) * (X + Y) / (X - Y)
    let L := n * (1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)))
      + (0.58 + p) * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X))
    let D := 1 + (52.5 * 0.4 / 3.96) / 5 *
      (Y * (0.58 + q) ^ 2 / (X + 2 * Y) + X * (0.58 + p) ^ 2 / (Y + 2 * X))
    let R := 4 * X * Y / (X + Y) ^ 2
    R * (0.018 + 0.324 * n + 1.45 * n ^ 2) ≤
      (245 * 0.4 / 12) * R * L ^ 2 / (4 * D) := by
  intro n L D R
  rcases (hy.trans hxy).eq_or_lt with h | hx
  · simp [R, ← h]
  have hn : 0 ≤ n := div_nonneg (mul_nonneg (sub_nonneg.mpr hpq) (by positivity))
    (sub_nonneg.mpr hxy)
  have hR : 0 ≤ R := by unfold R; positivity
  have hB : 2.206 ≤ 3 - 2 * A := by linarith only [hA']
  have h₁ : 0.9735 ≤ 1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul (le_refl X) hA' hA hx.le, hxy, hy]
  have h₂ : 0.1086 ≤
      (0.58 + p) * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X)) := by
    have ha : 0.554 ≤ 0.58 + p := by linarith only [hp]
    calc
      _ ≤ 0.554 * 2.206 * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [sq_nonneg (X - Y), sq_nonneg (X + Y)]
      _ ≤ _ := by gcongr
  have hL : 0.9735 * n + 0.1086 ≤ L := by
    rw [mul_comm 0.9735]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hn) h₂
  exact centered_pair_quadratic hn hR hL (by unfold D; positivity)
    (centered_pair_denominator hx hy hp hpq hq)

end HarmonicMap
