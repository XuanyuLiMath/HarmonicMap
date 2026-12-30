module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The lower bound for each pair before (ZE)

In `main.tex` III.1.13 the diagonal adjustment gives a nonnegative divided
difference. Bound the two coefficients of its affine expression in (JW)
separately, then compare the three coefficients after squaring.
-/

public section

namespace HarmonicMap

private theorem ze_quadratic {n L D R H A : ℝ} (hn : 0 ≤ n) (hR : 0 ≤ R)
    (hH : R / 9 ≤ H) (hA : 2.206 ≤ 3 - 2 * A)
    (hL : 0.9735 * n + 0.1137 ≤ L) (hD : 0 < D) (hD' : D ≤ 1.453) :
    R * (0.073 + 0.309 * n + 1.329 * n ^ 2) ≤
      0.308 * (3 - 2 * A) ^ 2 / 3 * H + (245 * 0.4 / 12) * R * L ^ 2 / (4 * D) := by
  calc
    _ ≤ R * (0.308 * 2.206 ^ 2 / 3 / 9 +
        (245 * 0.4 / 12) * (0.9735 * n + 0.1137) ^ 2 / (4 * 1.453)) := by
      apply mul_le_mul_of_nonneg_left _ hR
      ring_nf
      linarith only [hn, sq_nonneg n]
    _ = 0.308 * 2.206 ^ 2 / 3 * (R / 9) +
        (245 * 0.4 / 12) * R * (0.9735 * n + 0.1137) ^ 2 / (4 * 1.453) := by ring
    _ ≤ _ := by gcongr

private theorem ze_denominator {X Y p q : ℝ} (hx : 0 < X) (hy : 0 ≤ Y)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 0.22) :
    1 + (52.5 * 0.4 / 3.96) / 5 *
      (Y * (0.58 + q) ^ 2 / (X + 2 * Y) + X * (0.58 + p) ^ 2 / (Y + 2 * X)) ≤ 1.453 := by
  have hq₀ := hp.trans hpq
  have hw : Y * 0.8 ^ 2 / (X + 2 * Y) + X * 0.8 ^ 2 / (Y + 2 * X) ≤ 0.8 ^ 2 * (2 / 3) := by
    field_simp
    linarith only [sq_nonneg (X - Y)]
  calc
    _ ≤ 1 + (52.5 * 0.4 / 3.96) / 5 *
        (Y * 0.8 ^ 2 / (X + 2 * Y) + X * 0.8 ^ 2 / (Y + 2 * X)) := by
      gcongr <;> linarith only [hpq, hq]
    _ ≤ _ := by linarith only [hw]

/-- The summand in (JW) for the test of III.1.13 dominates the quadratic
used in (ZE), including coincident or vanishing axes. -/
theorem self_ze_pair {X Y p q A : ℝ} (hy : 0 ≤ Y) (hxy : Y ≤ X)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 0.22) (hA : 0 ≤ A) (hA' : A ≤ 0.397) :
    let n := (q - p) * (X + Y) / (X - Y)
    let L := n * (1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)))
      + (0.58 + p) * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X))
    let D := 1 + (52.5 * 0.4 / 3.96) / 5 *
      (Y * (0.58 + q) ^ 2 / (X + 2 * Y) + X * (0.58 + p) ^ 2 / (Y + 2 * X))
    let R := 4 * X * Y / (X + Y) ^ 2
    R * (0.073 + 0.309 * n + 1.329 * n ^ 2) ≤
      0.308 * (3 - 2 * A) ^ 2 / 3 * (X * Y / ((X + 2 * Y) * (Y + 2 * X)))
        + (245 * 0.4 / 12) * R * L ^ 2 / (4 * D) := by
  intro n L D R
  rcases (hy.trans hxy).eq_or_lt with h | hx
  · simp [R, ← h]
  have hn : 0 ≤ n := div_nonneg (mul_nonneg (sub_nonneg.mpr hpq) (by positivity))
    (sub_nonneg.mpr hxy)
  have hR : 0 ≤ R := by unfold R; positivity
  have hH : R / 9 ≤ X * Y / ((X + 2 * Y) * (Y + 2 * X)) := by
    unfold R
    field_simp
    linarith only [mul_nonneg hy (sq_nonneg (X - Y))]
  have hB : 2.206 ≤ 3 - 2 * A := by linarith only [hA']
  have h₁ : 0.9735 ≤ 1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul (le_refl X) hA' hA hx.le, hxy, hy]
  have h₂ : 0.1137 ≤
      (0.58 + p) * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X)) := by
    calc
      _ ≤ 0.58 * 2.206 * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith only [sq_nonneg (X - Y), sq_nonneg (X + Y)]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hp
  have hL : 0.9735 * n + 0.1137 ≤ L := by
    rw [mul_comm 0.9735]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hn) h₂
  exact ze_quadratic hn hR hH hB hL (by unfold D; positivity)
    (ze_denominator hx hy hp hpq hq)

end HarmonicMap
