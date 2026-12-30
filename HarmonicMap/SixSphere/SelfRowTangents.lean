module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# III.1.8. Lower lines for the first comparison

Both reciprocal terms in (24) have tangent bounds at each
reference argument. All four lines in the table hold across the full range
of `z`. At the last endpoint the slope is smallest at the largest spread.
-/

public section

namespace HarmonicMap

/-- Stated once for its uses here and in `SelfSecondTangents`, `SelfThirdTangents`. -/
theorem self_row_reciprocal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (2 * y - x) / y ^ 2 ≤ 1 / x := by
  rw [div_le_div_iff₀ (sq_pos_of_pos hy) hx]
  linarith only [sq_nonneg (x - y)]

private theorem row_tangent {z : ℝ} (hz : 0 < z) (hz' : z ≤ 2.323)
    (p : ℝ) (hp : 0 < p) (hp' : p ≤ 2.323) :
    (2 * (1 - 0.2407 * p) - (1 - 0.2407 * z)) / (1 - 0.2407 * p) ^ 2 ≤
      1 / (1 - 0.2407 * z) ∧
    (2 * p - z) / p ^ 2 ≤ 1 / z :=
  ⟨self_row_reciprocal (by linarith only [hz']) (by linarith only [hp']), self_row_reciprocal hz hp⟩

/-- The rounded lower lines used after (24), including the two lines for
the comparison at mean parameter `0.2` and the bound beyond `z = 1.8`. -/
theorem self_row_tangents {z : ℝ} (hz : 0 < z) (hz' : z ≤ 2.323) :
    let B := 1.2 / (1 - 0.2407 * z) - 1.6252 - 0.0056 * z + 0.3177 / z
    let L := fun d : ℝ => B + (0.4868 / z - 0.0336) * (d - 0.75)
    (z ≤ 0.60 → 0.30 ≤ B) ∧
    0.228 + 0.025 * z ≤ B ∧
    0.049 + 0.214 * z ≤ B ∧
    -0.234 + 0.454 * z ≤ B ∧
    -0.563 + 0.673 * z ≤ B ∧
    0.698 + 0.248 * z ≤ L 1.35 + 0.148 * z + 0.29 * z ^ 2 ∧
    0.876 + 0.14 * z ≤ L 1.51 + 0.148 * z + 0.29 * z ^ 2 ∧
    (1.8 ≤ z → ∀ d : ℝ, 0.75 ≤ d → d ≤ 1.51 →
      0.62 + 0.67 * (z - 1.8) + 0.236 * (d - 0.75) ≤ L d) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨ha, hb⟩ := row_tangent hz hz' 0.60 (by norm_num) (by norm_num)
    ring_nf at ha hb ⊢
    linarith only [ha, hb, h]
  · obtain ⟨ha, hb⟩ := row_tangent hz hz' 0.86 (by norm_num) (by norm_num)
    ring_nf at ha hb ⊢
    linarith only [ha, hb, hz']
  · obtain ⟨ha, hb⟩ := row_tangent hz hz' 1.04 (by norm_num) (by norm_num)
    ring_nf at ha hb ⊢
    linarith only [ha, hb, hz]
  · obtain ⟨ha, hb⟩ := row_tangent hz hz' 1.35 (by norm_num) (by norm_num)
    ring_nf at ha hb ⊢
    linarith only [ha, hb, hz']
  · obtain ⟨ha, hb⟩ := row_tangent hz hz' 1.65 (by norm_num) (by norm_num)
    ring_nf at ha hb ⊢
    linarith only [ha, hb, hz']
  · obtain ⟨ha, hb⟩ := row_tangent hz hz' 0.85 (by norm_num) (by norm_num)
    ring_nf at ha hb ⊢
    linarith only [ha, hb, hz', sq_nonneg (z - 0.85)]
  · obtain ⟨ha, hb⟩ := row_tangent hz hz' 0.85 (by norm_num) (by norm_num)
    ring_nf at ha hb ⊢
    linarith only [ha, hb, hz, sq_nonneg (z - 0.85)]
  · intro h d hd hd'
    obtain ⟨ha, hb⟩ := row_tangent hz hz' 1.8 (by norm_num) (by norm_num)
    ring_nf at ha hb ⊢
    linarith only [ha, hb, hd, h, mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hd),
      mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr h)]

end HarmonicMap
