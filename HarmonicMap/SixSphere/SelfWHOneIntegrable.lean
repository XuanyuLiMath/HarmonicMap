module

public import HarmonicMap.Defs.SelfWHForm
public import HarmonicMap.Defs.SelfWHLower
public import HarmonicMap.SixSphere.SelfWJIntegrable
import Mathlib.Tactic.FunProp

/-!
# Simple poles in the first angular comparison

III.4F.1, (WH4) of `main.tex` lines 15580–15620. The signed height
density absorbs the reciprocal squared radius in each coefficient.
The weighted difference is continuous even at the two poles.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓗" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin 6)))

private theorem wh_one_pole (a : 𝔼) (ha : ‖a‖ = 1) {A G : ℝ → ℝ}
    (hA : Continuous A) (hG : ContinuousOn G (Icc (-1) 1)) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let f := fun t => (A t + c / (1 - t ^ 2)) * G t
    Integrable f ν ∧ ContinuousOn (fun t => (1 - t ^ 2) ^ 2 * f t) (Icc (-1) 1) := by
  intro ν f
  have hs : Continuous fun t : ℝ => 1 - t ^ 2 := continuous_const.sub (continuous_id.pow 2)
  have h : ContinuousOn (fun t => (1 - t ^ 2) * ((1 - t ^ 2) * A t + c) * G t)
      (Icc (-1) 1) := (hs.mul ((hs.mul hA).add continuous_const)).continuousOn.mul hG
  refine ⟨self_wj_integrable a ha hA hG c, h.congr ?_⟩
  intro t _
  dsimp only [f]
  by_cases ht : 1 - t ^ 2 = 0
  · simp [ht]
  · rw [← mul_assoc, sq (1 - t ^ 2), mul_assoc (1 - t ^ 2) (1 - t ^ 2), mul_add,
      mul_div_cancel₀ _ ht]

/-- Both first-mode potentials are integrable, and the weighted difference extends to the poles. -/
theorem self_wh_one_integrable (a : 𝔼) (ha : ‖a‖ = 1) {V D : ℝ → 𝓗}
    (hv : ContinuousOn V (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun z => selfWHOneForm z ‖D z‖ ‖V z‖
    let P := fun z => selfWHOnePhi (1 - z ^ 2) * ‖V z‖ ^ 2
    Integrable F ν ∧ Integrable P ν ∧
      ContinuousOn (fun z => (1 - z ^ 2) ^ 2 * (F z - P z)) (Icc (-1) 1) := by
  intro ν F P
  let B := fun z : ℝ => selfWRBc + 1.14 * (1 - z ^ 2)
  let A := fun z : ℝ => 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
    1.14 * (1 - 7 * z ^ 2)
  let C := fun z => selfWRPotential z + 5 * A z
  let Q := fun z : ℝ =>
    let s := 1 - z ^ 2
    2.757 + 38.84 * s - 13.915 * s ^ 2 - 4.15 * s ^ 3 + 0.139 * s ^ 4
  have hb : Continuous B := by unfold B; fun_prop
  have hc : Continuous C := by unfold C A selfWRPotential; fun_prop
  have hq : Continuous Q := by unfold Q; fun_prop
  obtain ⟨iD, cD⟩ := wh_one_pole a ha hb (hd.norm.pow 2) selfWRSigma
  obtain ⟨iV, cV⟩ := wh_one_pole a ha hc (hv.norm.pow 2) (5 * selfWRSigma)
  obtain ⟨iP, cP⟩ := wh_one_pole a ha hq (hv.norm.pow 2) 5.257
  have he : F = fun z => (B z + selfWRSigma / (1 - z ^ 2)) * ‖D z‖ ^ 2 +
      (C z + 5 * selfWRSigma / (1 - z ^ 2)) * ‖V z‖ ^ 2 := by
    funext z
    unfold F selfWHOneForm C
    rw [add_assoc (selfWRPotential z), mul_div_assoc, ← mul_add]
  rw [he]
  refine ⟨iD.add iV, iP, ?_⟩
  simp only [mul_sub, mul_add]
  exact (cD.add cV).sub cP

end HarmonicMap
