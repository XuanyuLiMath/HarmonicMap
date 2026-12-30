module

public import HarmonicMap.Defs.SelfMJ
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The trace potential at the two poles

III.6B.4 and III.7C.1 of `main.tex`. The weak denominator is at
least one quarter for every radius.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Continuity of the trace potential as a function of height. -/
theorem self_mj_radius (p l R : ℝ) :
    Continuous (fun t : ℝ => selfETTrace p l R (Real.sqrt (1 - t ^ 2))) := by
  have h₁ : ∀ r : ℝ, selfWRSixW (1 - r ^ 2) ≠ 0 := by
    intro r
    unfold selfWRSixW
    linarith only [sq_nonneg r]
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  have h₂ : Continuous (fun t => selfWRSixW (1 - r t ^ 2)) := by
    unfold selfWRSixW r
    fun_prop
  have h₃ : Continuous (fun t => 14 * R * r t ^ 2 / selfWRSixW (1 - r t ^ 2)) :=
    (show Continuous (fun t => 14 * R * r t ^ 2) by unfold r; fun_prop).div h₂
      (fun t => h₁ (r t))
  have h₄ : Continuous (fun t => 42.7562 / (1 + r t)) :=
    continuous_const.div (show Continuous (fun t => 1 + r t) by unfold r; fun_prop)
      (by intro t; unfold r; positivity)
  have hc : Continuous r := by unfold r; fun_prop
  dsimp only [selfETTrace]
  refine Continuous.add (Continuous.sub ?_ h₃) (Continuous.mul ?_ ?_)
  · fun_prop
  · fun_prop
  · exact (h₄.sub continuous_const).add (continuous_const.mul hc)

end HarmonicMap
