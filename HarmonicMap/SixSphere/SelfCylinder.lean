module

public import HarmonicMap.SixSphere.SelfCylinderStress
public import HarmonicMap.SixSphere.SelfCylinderTransfer
public import HarmonicMap.SixSphere.SelfCylinderWeighted

/-!
# The two cylinder stress identities

III.2A.2, `main.tex` lines 10548–10574. Retain the same angular
parametrization and the same linear comparison for (Cyl) and (2A.1).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The unweighted and weighted stress tests on the angular displacement. -/
theorem self_cylinder {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (B : 𝔽 →ₗᵢ[ℝ] 𝔼)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (P : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (P ξ) + (⟪ξ, e (Fin.last 6)⟫ : ℝ) • e (Fin.last 6))
    (hz : ∀ y z, ⟪B y + (z : ℝ) • e (Fin.last 6), e (Fin.last 6)⟫ = z)
    (L : 𝔽 →L[ℝ] 𝔼) :
    let a := e (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let G := fun ξ => ‖conformalField u a ξ‖ ^ 2
    let F := fun (z : ℝ) (y : 𝔽) => B (Real.sqrt (1 - z ^ 2) • y) + z • a
    let X := fun z y => u (F z y) - L y
    let J := fun z => ∫ η : 𝕋, gradNormSq (homExt (X z)) η - 5 * ‖X z η‖ ^ 2 ∂σ
    linkEnergy u - 25 / 4 = 3 / 4 * (∫ ξ : 𝕊, G ξ ∂μ) + 5 / 4 * (∫ z, J z ∂ν) ∧
      (∫ z, (1 - 7 * z ^ 2) * J z ∂ν) = ∫ ξ : 𝕊, (1 + Z ξ ^ 2) * G ξ ∂μ := by
  intro a Z ν G F X J
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have ht := self_cylinder_transfer hu e B hB h P hp hz L
  constructor
  · have hs := ht (fun _ => 1) (fun _ => 0) continuous_const continuous_const
    simp only [one_mul, zero_mul, integral_zero, sub_zero] at hs
    have he := self_cylinder_stress hu hharm a ha
    exact he.trans (congrArg (fun t => 3 / 4 * (∫ ξ : 𝕊, G ξ ∂μ) + 5 / 4 * t) hs)
  · have hs := ht (fun z => 1 - 7 * z ^ 2) (fun z => 1 + z ^ 2)
      (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))
      (continuous_const.add (continuous_id.pow 2))
    exact sub_eq_zero.mp (hs.symm.trans (self_cylinder_weighted hu hharm a ha))

end HarmonicMap
