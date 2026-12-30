module

public import HarmonicMap.SixSphere.SelfXYDeficit
public import HarmonicMap.SixSphere.SelfCylinderMatched
public import HarmonicMap.SixSphere.SelfXYCylinderIntegrable
import Mathlib.Tactic.Linarith

/-!
# Angular displacement and axial energy

III.4C.1, (4C.1) of `main.tex`. Apply the cap bound to the
unweighted displacement term in the cylinder stress identity.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The two small displacement bounds used in the estimates of the seventh column. -/
theorem self_xy_cylinder {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let L := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • f i.castSucc
    let a := e (Fin.last 6)
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let G := fun ξ => ‖conformalField u a ξ‖ ^ 2
    let F := fun (z : ℝ) (y : 𝔽) => B (Real.sqrt (1 - z ^ 2) • y) + z • a
    let X := fun z y => u (F z y) - L y
    let N := fun z => ∫ η : 𝕋, ‖X z η‖ ^ 2 ∂σ
    let D := fun z => ∫ η : 𝕋, gradNormSq (homExt (X z)) η ∂σ
    let ε := 75 * Real.pi / 256 - (∑ i : Fin 6, α i.castSucc) / 7
    ε < 0.01865 → linkEnergy u - 6 < 0.388 →
    Integrable N ν ∧ Integrable D ν ∧ (∫ z, N z ∂ν) < 0.0728 ∧
    (∫ z, D z ∂ν) + 0.6 * (∫ ξ : 𝕊, G ξ ∂μ) =
      0.8 * (linkEnergy u - 6 - 0.25) + 5 * (∫ z, N z ∂ν) ∧
    (∫ z, D z ∂ν) + 0.6 * (∫ ξ : 𝕊, G ξ ∂μ) < 0.48 := by
  intro B L a Z ν G F X N D ε he ht
  let J := fun z => ∫ η : 𝕋, gradNormSq (homExt (X z)) η - 5 * ‖X z η‖ ^ 2 ∂σ
  obtain ⟨B', P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  obtain ⟨L', hL, -, -⟩ := self_angular_frame f
  have hi := self_xy_cylinder_integrable hu e B' hB h P hp hz L'.toContinuousLinearMap
  rw [show ⇑B' = B from funext hB, show ⇑L'.toContinuousLinearMap = L from funext hL] at hi
  have iJ : Integrable J ν := hi.1
  have hd : D =ᵐ[ν] fun z => J z + 5 * N z := hi.2
  have iN : Integrable N ν := (self_xy_deficit hu hA he).1
  have hn : (∫ z, N z ∂ν) < 0.0728 := (self_xy_deficit hu hA he).2.2
  have h₁ : linkEnergy u - 25 / 4 =
      3 / 4 * (∫ ξ : 𝕊, G ξ ∂μ) + 5 / 4 * (∫ z, J z ∂ν) :=
    (self_cylinder_matched hu hharm e f).1
  have h₂ : (∫ z, D z ∂ν) = (∫ z, J z ∂ν) + 5 * (∫ z, N z ∂ν) := by
    rw [integral_congr_ae hd, integral_add iJ (iN.const_mul _), integral_const_mul]
  refine ⟨iN, (iJ.add (iN.const_mul 5)).congr hd.symm, hn, ?_, ?_⟩
  · linarith only [h₁, h₂]
  · linarith only [h₁, h₂, hn, ht]

end HarmonicMap
