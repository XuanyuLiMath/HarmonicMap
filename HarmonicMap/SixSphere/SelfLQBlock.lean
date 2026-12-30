module

public import HarmonicMap.Defs.SelfLQ
public import HarmonicMap.SixSphere.SelfLOProfile
import Mathlib.Tactic.Linarith

/-!
# Substitution of the two floors in (EV6)

III.7B.1 of `main.tex`. The positive reserve controls the
higher modes. The constant correction can be increased by
decreasing the constant floor.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Positivity of the determinant and comparison of the two corrections in (EV6). -/
theorem self_lq_block {A P Z D L B r : ℝ} (h : selfLQBlock A P Z D L B r) :
    0 < L ∧ 0 < D - L ∧ P ^ 2 / (Z - L) < A ∧ 0 < A * Z - P ^ 2 ∧
    max ((A - P ^ 2 / (Z - L))⁻¹ - L⁻¹) 0 ≤ B⁻¹ - L⁻¹ := by
  obtain ⟨hb, hbl, hr, hd, hz, ha⟩ := h
  have hl := hb.trans_le hbl
  have h₀ : P ^ 2 / (Z - L) < A := sub_pos.mp (hb.trans_le ha)
  have he := (self_lk_block hl hz h₀ 0 0).2.1
  have hi := one_div_le_one_div_of_le hb ha
  have hj := one_div_le_one_div_of_le hb hbl
  simp only [one_div] at hi hj
  exact ⟨hl, by linarith only [hr, hd], h₀, he,
    max_le (sub_le_sub hi le_rfl) (sub_nonneg.mpr hj)⟩

end HarmonicMap
