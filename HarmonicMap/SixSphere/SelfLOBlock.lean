module

public import HarmonicMap.SixSphere.SelfLKBlock
public import HarmonicMap.Defs.SelfLO
import Mathlib.Tactic.Linarith

/-!
# Inverting the comparison form

III.6B.2 of `main.tex`. The scalar block estimate applies to
norms by choosing the sign of the second entry to give the
least possible mixed product. The same sign gives the largest
mixed product in the inverse.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem lo_sign (P : ℝ) (x y : E) :
    ∃ t : ℝ, t ^ 2 = ‖y‖ ^ 2 ∧ P * ‖x‖ * t ≤ P * ⟪x, y⟫ := by
  have h := abs_real_inner_le_norm x y
  rcases le_total 0 P with hp | hp
  · refine ⟨-‖y‖, neg_sq _, ?_⟩
    rw [mul_neg, mul_assoc, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le h) hp
  · refine ⟨‖y‖, rfl, ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonpos_left (le_of_abs_le h) hp

/-- Both form bounds in (EV6), including the full orthogonal complement. -/
theorem self_lo_block {A P Z D L R : ℝ} (hl : 0 < L) (hd : L ≤ D) (he : L < Z)
    (ha : P ^ 2 / (Z - L) < A) (x y : E) (hr : 0 ≤ R) :
    let d := A - P ^ 2 / (Z - L)
    0 < d ∧ 0 < A * Z - P ^ 2 ∧
      d * ‖x‖ ^ 2 + L * (‖y‖ ^ 2 + R) ≤ selfLOForm A P Z D x y R ∧
      selfLOInverse A P Z D x y R ≤
        L⁻¹ * (‖x‖ ^ 2 + ‖y‖ ^ 2 + R) + max (d⁻¹ - L⁻¹) 0 * ‖x‖ ^ 2 := by
  intro d
  obtain ⟨t, ht, h⟩ := lo_sign P x y
  obtain ⟨hd', hdet, hf, hi⟩ := self_lk_block hl he ha ‖x‖ t
  rw [ht] at hf hi
  refine ⟨hd', hdet, ?_, ?_⟩
  · unfold selfLOForm d
    linarith only [hf, h, mul_le_mul_of_nonneg_right hd hr]
  · have hm : (Z * ‖x‖ ^ 2 - 2 * P * ⟪x, y⟫ + A * ‖y‖ ^ 2) / (A * Z - P ^ 2) ≤
        (Z * ‖x‖ ^ 2 - 2 * P * ‖x‖ * t + A * ‖y‖ ^ 2) / (A * Z - P ^ 2) :=
      div_le_div_of_nonneg_right (by linarith only [h]) hdet.le
    have hu := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hl hd) hr
    rw [one_div, one_div] at hu
    unfold selfLOInverse d
    linarith only [hm.trans hi, hu]

end HarmonicMap
