module

public import HarmonicMap.Defs.SelfMG
public import HarmonicMap.SixSphere.SelfOddProfiles

/-!
# Normalization and orthogonality of the two modes

III.6B.4 of `main.tex`. The third and fifth modes have the
normalization already used for the odd linear coefficient in (RE12).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Unit norms and the three zero inner products needed in (ET2). -/
theorem self_mg_orthogonal (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, selfMGThree t ^ 2 ∂ν) = 1 ∧ (∫ t, selfMGFive t ^ 2 ∂ν) = 1 ∧
      (∫ t, r t * selfMGThree t ∂ν) = 0 ∧ (∫ t, r t * selfMGFive t ∂ν) = 0 ∧
      (∫ t, selfMGThree t * selfMGFive t ∂ν) = 0 := by
  obtain ⟨-, -, h₁, h₂, h₃, h₄, h₅, -⟩ := self_odd_profiles a ha
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

end HarmonicMap
