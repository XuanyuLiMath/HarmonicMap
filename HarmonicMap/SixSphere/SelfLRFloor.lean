module

public import HarmonicMap.SixSphere.SelfLQBlock
public import HarmonicMap.SixSphere.SelfLRSquare
import Mathlib.Tactic.Linarith

/-!
# The two floors for the varying source

III.6B.3 of `main.tex`. Use the inverse parameters on the
translated radial coefficients. Keep the two linear
pairings signed until after the translation.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Reserve the constant floor and the common floor in the low block. -/
theorem self_lr_floor {A P Z D L B r : ℝ} (h : selfLQBlock A P Z D L B r) (x y : E) :
    B * ‖x‖ ^ 2 + L * ‖y‖ ^ 2 ≤ A * ‖x‖ ^ 2 + 2 * P * ⟪x, y⟫ + Z * ‖y‖ ^ 2 := by
  obtain ⟨hl, hd, ha, -, -⟩ := self_lq_block h
  have hz := h.2.2.2.2.1
  have hb := h.2.2.2.2.2
  have ht := (self_lo_block hl (sub_pos.mp hd).le hz ha x y le_rfl).2.2.1
  simp only [selfLOForm, add_zero, mul_zero] at ht
  exact (add_le_add (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) le_rfl).trans ht

/-- The varying source on a single translated coordinate, before summing the three modes. -/
theorem self_lr_shift {L : ℝ} (hl : 0 < L) (v x m : E) :
    ⟪v, m⟫ - L⁻¹ * ‖v‖ ^ 2 / 4 ≤ L * ‖x - m‖ ^ 2 + ⟪v, x⟫ := by
  have h := self_lr_young hl v (x - m)
  rw [inner_sub_right, div_eq_inv_mul (‖v‖ ^ 2) L] at h
  linarith only [h]

end HarmonicMap
