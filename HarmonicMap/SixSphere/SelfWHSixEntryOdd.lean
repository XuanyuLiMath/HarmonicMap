module

public import HarmonicMap.SixSphere.SelfWHSixOdd
public import HarmonicMap.SixSphere.SelfWHSixLift
import Mathlib.Tactic.FunProp

/-!
# An entry in the odd-source table

III.4F.2 of `main.tex`. Measure the tail relative to the given
round projection and use the angular normalization of the test vector.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

local notation "𝓚" => sphericalHarmonic 5 1

/-- A normalized entry of the odd source and the nonnegativity of the residual mass. -/
theorem self_wh_six_entry_odd (a : 𝔼) (ha : ‖a‖ = 1)
    {V : ℝ → 𝓗} (hv : ContinuousOn V (Icc (-1) 1)) {v : 𝓗} (hv' : v ∈ 𝓚)
    (b : 𝔽) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let h := fun t => r t * (t ^ 2 - 1 / 9)
    let w := harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), b⟫ : ℝ))
    let F := fun t => f t * ⟪V t, w⟫
    let R := fun t => V t - h t • v
    let M := ∫ t, ‖h t • v‖ ^ 2 ∂ν
    let N := (∫ t, ‖V t‖ ^ 2 ∂ν) - M
    let p := ∫ t, r t * f t ∂ν
    let q := ∫ t, h t * f t ∂ν
    (2079 / 32 * q ^ 2 ≤ l ^ 2 ∧
      (∫ t, f t ^ 2 ∂ν) - 7 / 6 * p ^ 2 - 2079 / 32 * q ^ 2 ≤ d ^ 2) →
    (∀ u ∈ 𝓚, (∫ t, r t * ⟪R t, u⟫ ∂ν) = 0 ∧
      (∫ t, h t * ⟪R t, u⟫ ∂ν) = 0) →
    0 ≤ N ∧ Integrable F ν ∧
      |∫ t, F t ∂ν| ≤ (l * Real.sqrt M + d * Real.sqrt N) * (‖b‖ / Real.sqrt 6) := by
  intro ν r h w F R M N p q hc ho
  obtain ⟨hw, -, hn⟩ := self_wh_six_lift b
  have hh : ContinuousOn h (Icc (-1) 1) := by unfold h r; fun_prop
  have hs : (∫ t, ‖R t‖ ^ 2 ∂ν) = N := self_wh_six_split a ha hh hv v (ho v hv').2
  refine ⟨by rw [← hs]; exact integral_nonneg fun _ => sq_nonneg _, ?_, ?_⟩
  · exact self_pair_integrable a ha (hf.mul (hv.inner (𝕜 := ℝ) continuousOn_const))
  · rw [← hn]
    exact self_wh_six_odd a ha hf hv w v hl hd hc (ho w hw).1 (ho w hw).2 (ho v hv').2

end HarmonicMap
