module

public import HarmonicMap.Defs.SelfSCForm
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# Integrability of the strong current and its two squares

III.5C.3 of `main.tex`. Continuity on the closed height interval suffices
for the current, its square completion and both sides of the derivative transfer.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem sc_regular_form (b m : 𝔽) {F Y D : ℝ → 𝔽}
    (hF : ContinuousOn F (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1)) :
    ContinuousOn (fun t => selfSCForm b m t (F t) (Y t) (D t)) (Icc (-1) 1) := by
  let s := fun t : ℝ => 1 - t ^ 2
  let v := m + (0.2 : ℝ) • b
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
  let V := fun t => 30.15375 * s t - 3.2385 * s t ^ 2 - 0.14025 * s t ^ 3
  let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * s t ^ 2) •
    (s t • m + (1 - 1.25 * s t) • b)
  let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • P t +
    (45 * (-1 + 9.4 * t ^ 2 - 7.2 * (t ^ 2) ^ 2)) • b
  let A := fun t => (63.75 * (1 + 0.10 * t ^ 2) * Real.sqrt (s t)) • j + selfPairP b v t
  have cs : Continuous s := by unfold s; fun_prop
  have cP : Continuous P := by unfold P; fun_prop
  have cV : Continuous V := by unfold V; fun_prop
  have cW : Continuous W := by unfold W; fun_prop
  have cE : Continuous E := by unfold E; fun_prop
  have cA : Continuous A := by unfold A selfPairP; fun_prop
  change ContinuousOn (fun t =>
    (⟪F t, A t⟫ + ⟪(1 / 6 : ℝ) • (F t + Real.sqrt 5 • Y t), E t⟫ -
      Real.sqrt 5 / 3 * V t * ⟪F t, Y t⟫) +
    ((26 + 5.28 * s t) * ‖Y t‖ ^ 2 + 5.5 * ‖D t‖ ^ 2)) (Icc (-1) 1)
  fun_prop

/-- The six terms integrated in the square completion of (SC3). -/
theorem self_sc_regular (a : 𝔼) (ha : ‖a‖ = 1) (b m : 𝔽) {F Y D : ℝ → 𝔽}
    (hF : ContinuousOn F (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => selfSCShift b m t (Y t) (D t)) ν ∧
    Integrable (selfSCCost b m) ν ∧
    Integrable (fun t => (1 - t ^ 2) * ‖F t‖ ^ 2) ν ∧
    Integrable (fun t => selfSCForm b m t (F t) (Y t) (D t)) ν ∧
    Integrable (fun t => t * (1 - 0.8 * t ^ 2) * ⟪D t, b⟫) ν ∧
    Integrable (fun t => (-1 + 9.4 * t ^ 2 - 7.2 * (t ^ 2) ^ 2) * ⟪Y t, b⟫) ν := by
  intro ν
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals apply self_pair_integrable a ha
  · dsimp only [selfSCShift]
    fun_prop
  · unfold selfSCCost
    fun_prop
  · fun_prop
  · exact sc_regular_form b m hF hY hD
  · fun_prop
  · fun_prop

end HarmonicMap
