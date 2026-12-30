module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairs involving the seventh axis in (J8)

III.1.21, `main.tex` lines 9338–9365. The small ratio of the two
axes improves both the affine numerator and the denominator in (JW).
-/

public section

namespace HarmonicMap

private theorem thirteen_denominator {X Y b c : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hr : Y ≤ 0.29 * X) (hb : 0.587 ≤ b) (hb' : b ≤ 0.625)
    (hc : 0 ≤ c) (hc' : c ≤ 0.87) :
    1 + (52.5 * 0.425 / 3.96) / 5 *
      (Y * c ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X)) ≤ 1.377 := by
  have h₁ : Y * c ^ 2 / (X + 2 * Y) ≤ 0.87 ^ 2 * 0.29 / 1.58 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hr, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc hc' 2) hy.le]
  have h₂ : X * b ^ 2 / (Y + 2 * X) ≤ 0.625 ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hb0 : 0 ≤ b := by linarith only [hb]
    linarith only [hy, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb' 2) hx.le]
  linarith only [h₁, h₂]

private theorem thirteen_affine {X Y b A n : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hr : Y ≤ 0.29 * X) (hb : 0.587 ≤ b) (hA : A ≤ 0.303) (hn : 0 ≤ n) :
    1.051 * n + 0.127 ≤ n * (1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y))) +
      b * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X)) := by
  have h₁ : 1.051 ≤ 1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)) := by
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    linarith only [hr, hx, mul_le_mul_of_nonneg_right hA hx.le]
  have h₂ : 1.29 ^ 2 / (5 * 1.58 * 2.29) ≤
      (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hr)
      (show 0 ≤ X - 0.29 * Y by linarith only [hx, hr])]
  rw [mul_comm 1.051, mul_div_assoc (b * (3 - 2 * A))]
  refine add_le_add (mul_le_mul_of_nonneg_left h₁ hn) ?_
  have h₃ : 3 - 2 * 0.303 ≤ 3 - 2 * A := by linarith only [hA]
  have hb0 : 0 ≤ b := by linarith only [hb]
  refine le_trans (b := 0.587 * (3 - 2 * 0.303) * (1.29 ^ 2 / (5 * 1.58 * 2.29)))
    (by norm_num) ?_
  exact mul_le_mul (mul_le_mul hb h₃ (by norm_num) hb0) h₂ (by norm_num)
    (mul_nonneg hb0 (by linarith only [hA]))

/-- Sharp gain for a pair whose smaller axis is at most 29 percent of the larger axis. -/
theorem self_g_thirteen_pair {X Y b c A n : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (hr : Y ≤ 0.29 * X) (hb : 0.587 ≤ b) (hb' : b ≤ 0.625)
    (hc : 0 ≤ c) (hc' : c ≤ 0.87) (hA : A ≤ 0.303) (hn : 0 ≤ n) :
    let L := n * (1 + ((1 - A) * X - Y) / (5 * (X + 2 * Y)))
      + b * (3 - 2 * A) * (X + Y) ^ 2 / (5 * (X + 2 * Y) * (Y + 2 * X))
    let D := 1 + (52.5 * 0.425 / 3.96) / 5 *
      (Y * c ^ 2 / (X + 2 * Y) + X * b ^ 2 / (Y + 2 * X))
    let R := 4 * X * Y / (X + Y) ^ 2
    R * (0.090 + 0.419 * n + 1.72 * n ^ 2) ≤
      0.308 * (3 - 2 * A) ^ 2 / 3 * (X * Y / ((X + 2 * Y) * (Y + 2 * X)))
        + (245 * 0.425 / 12) * R * L ^ 2 / (4 * D) := by
  intro L D R
  have hL : 1.051 * n + 0.127 ≤ L := thirteen_affine hx hy hr hb hA hn
  have hD : 0 < D := by unfold D; positivity
  have hD' : D ≤ 1.377 := thirteen_denominator hx hy hr hb hb' hc hc'
  have hR : 0 ≤ R := by unfold R; positivity
  have hH : R / 9 ≤ X * Y / ((X + 2 * Y) * (Y + 2 * X)) := by
    unfold R
    field_simp
    linarith only [sq_nonneg (X - Y)]
  have hKA : 3 - 2 * 0.303 ≤ 3 - 2 * A := by linarith only [hA]
  calc
    _ ≤ R * (0.308 * (3 - 2 * 0.303) ^ 2 / 3 / 9 +
        (245 * 0.425 / 12) * (1.051 * n + 0.127) ^ 2 / (4 * 1.377)) := by
      apply mul_le_mul_of_nonneg_left _ hR
      ring_nf
      linarith only [hn, sq_nonneg n]
    _ = 0.308 * (3 - 2 * 0.303) ^ 2 / 3 * (R / 9) +
        (245 * 0.425 / 12) * R * (1.051 * n + 0.127) ^ 2 / (4 * 1.377) := by ring
    _ ≤ _ := by
      have h0 : 0 ≤ (3 - 2 * 0.303 : ℝ) := by norm_num
      gcongr

end HarmonicMap
