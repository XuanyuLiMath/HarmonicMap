module

public import HarmonicMap.SixSphere.SelfCylinder
public import HarmonicMap.SixSphere.SelfAngularCoordinates

/-!
# Cylinder stress in the matched bases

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

/-- Both stress identities with the comparison fixed by the two frames. -/
theorem self_cylinder_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let L := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let a := e (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let G := fun ξ => ‖conformalField u a ξ‖ ^ 2
    let F := fun (z : ℝ) (y : 𝔽) => B (Real.sqrt (1 - z ^ 2) • y) + z • a
    let X := fun z y => u (F z y) - L y
    let J := fun z => ∫ η : 𝕋, gradNormSq (homExt (X z)) η - 5 * ‖X z η‖ ^ 2 ∂σ
    linkEnergy u - 25 / 4 = 3 / 4 * (∫ ξ : 𝕊, G ξ ∂μ) + 5 / 4 * (∫ z, J z ∂ν) ∧
      (∫ z, (1 - 7 * z ^ 2) * J z ∂ν) = ∫ ξ : 𝕊, (1 + Z ξ ^ 2) * G ξ ∂μ := by
  intro B L
  obtain ⟨B', P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  obtain ⟨L', hL, -, -⟩ := self_angular_frame f
  have ht := self_cylinder hu hharm e B' hB h P hp hz L'.toContinuousLinearMap
  have he : ⇑B' = B := funext hB
  have hf : ⇑L'.toContinuousLinearMap = L := funext hL
  rw [he, hf] at ht
  exact ht

end HarmonicMap
