module

public import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.Tactic.FunProp

/-!
# Integrability for the rotation pairing

III.4C.2 of `main.tex`. Work with the two unexpanded integrals
and the angular means. No interchange of a series and a height
integral is needed in (4C.4).
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

/-- The mixed terms of (AE), (W7), and their combined angular mean. -/
theorem self_aw_four_integrable (a : 𝔼) (ha : ‖a‖ = 1)
    {g y D : ℝ → 𝕋 → ℝ}
    (hg : ContinuousOn g.uncurry 𝕂) (hy : ContinuousOn y.uncurry 𝕂)
    (hD : ContinuousOn D.uncurry 𝕂) {A N U : ℝ → ℝ}
    (hA : Continuous A) (hN : Continuous N) (hU : Continuous U) (K W α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let c := fun z => A z - α * z * U z
    let M := fun z => (∫ η, g z η ∂σ) * (∫ η, y z η ∂σ)
    let R := fun z => ∫ η, r z * (A z * g z η * y z η - 4 * N z * K * D z η) ∂σ
    let L := fun z => ∫ η, r z * z * (U z * g z η * y z η + W * D z η) ∂σ
    Integrable R ν ∧ Integrable L ν ∧ Integrable (fun z => 2 * r z * (c z * M z)) ν := by
  intro ν r c M R L
  have hr : Continuous r := by unfold r; fun_prop
  have hc : Continuous c := by unfold c; fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := (self_aw_mean hg).mul (self_aw_mean hy)
  have h₁ : ContinuousOn (fun q : ℝ × 𝕋 => r q.1) 𝕂 := (hr.comp continuous_fst).continuousOn
  have h₂ : ContinuousOn (fun q : ℝ × 𝕋 => A q.1) 𝕂 := (hA.comp continuous_fst).continuousOn
  have h₃ : ContinuousOn (fun q : ℝ × 𝕋 => 4 * N q.1 * K) 𝕂 := by fun_prop
  have h₄ : ContinuousOn (fun q : ℝ × 𝕋 => U q.1) 𝕂 := (hU.comp continuous_fst).continuousOn
  refine ⟨self_pair_integrable a ha ?_, self_pair_integrable a ha ?_,
    self_pair_integrable a ha (((continuousOn_const (c := (2 : ℝ))).mul hr.continuousOn).mul
      (hc.continuousOn.mul hM))⟩
  · exact self_aw_mean (g := fun z η => r z * (A z * g z η * y z η - 4 * N z * K * D z η))
      (h₁.mul (((h₂.mul hg).mul hy).sub (h₃.mul hD)))
  · exact self_aw_mean (g := fun z η => r z * z * (U z * g z η * y z η + W * D z η))
      ((h₁.mul continuous_fst.continuousOn).mul
        (((h₄.mul hg).mul hy).add ((continuousOn_const (c := W)).mul hD)))

end HarmonicMap
