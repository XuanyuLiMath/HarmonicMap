module

public import HarmonicMap.SixSphere.SelfNUY
public import HarmonicMap.SixSphere.SelfNUJK
import Mathlib.Tactic.Ring

/-!
# The totals above degree seven

III.7B.8 of `main.tex`. Sum the five entries in the
last table, keeping both lowering products in their original order.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- The high symmetric and skew remainders, before including degree seven. -/
theorem self_nu_higher {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (X V : ℝ) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    selfNULow X V +
      selfNUCost (Real.sqrt 120)⁻¹ 12.7 72.5 233 9.4 53.5 168 u₁ u₂ 0.913 X V +
      selfNUCost (Real.sqrt 120)⁻¹ 12.7 72.5 233 9.4 53.5 168 v₁ v₂ (0.913 * 0.1203) X V +
      selfNUCost 1 0.83 4.15 7.2 0.39 2.36 9.15 j₁ j₂ 0.0248 X V +
      selfNUCost 1 5.3 30 94 3.3 18.5 57 k₁ k₂ 0.0055 X V ≤
    selfNUQuad 4.65 4.99 1.34 X V ∧
    0.44 * (0.708 * X * V) +
      selfNUCost (Real.sqrt 30)⁻¹ 9.75 55.5 179 6.95 39.5 125 u₁ u₂ 0.708 X V +
      selfNUCost (Real.sqrt 30)⁻¹ 9.75 55.5 179 6.95 39.5 125 v₁ v₂ (0.708 * 0.1203) X V +
      selfNUCost 1 2.3 12.7 34.8 0.84 4.6 12.8 k₁ k₂ 0.013 X V ≤
    selfNUQuad 2.35 3.12 0.80 X V := by
  have hr := self_nu_y_r hg X V hx hv
  have hn := self_nu_y_n hg X V hx hv
  have ha := self_nu_cost_a hg X V hx hv
  have hb := self_nu_cost_b hg X V hx hv
  have hd := self_nu_cost_d hg X V hx hv
  constructor
  · refine (add_le_add (add_le_add hr ha) hb).trans_eq ?_
    unfold selfNUQuad
    ring
  · refine (add_le_add hn hd).trans_eq ?_
    unfold selfNUQuad
    ring

end HarmonicMap
