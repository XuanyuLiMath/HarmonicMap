module

public import HarmonicMap.SixSphere.SelfAdjacentAngular
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import HarmonicMap.Link.ColumnForms

/-!
# The angular divergence pulled back to the target

III.2B.3, `main.tex` lines 11134–11151. Pull the differentiated
component through the adjoint of the target frame.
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

/-- The angular zero expressed using the full target derivative in the current. -/
theorem self_adjacent_projected {U : 𝔽 → 𝔼} (hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ)
    (C : 𝔽 →ₗᵢ[ℝ] 𝔼) (c : 𝔽) :
    let p := fun w => C.toContinuousLinearMap.adjoint (U w)
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let g := fun w => (⟪w, p w⟫ : ℝ)
    let Tr := fun w => ∑ i, (⟪fderiv ℝ (homExt fun x => p x - x) w (e i), e i⟫ : ℝ)
    let y := fun w => (⟪U w, C c⟫ : ℝ)
    let θ := fun w : 𝔽 => (⟪w, c⟫ : ℝ)
    let R := fun w => (⟪fderiv ℝ (homExt U) w (p w - g w • w), C c⟫ : ℝ)
    let I := fun w => R w - (y w - g w * θ w) + (y w - θ w) * (Tr w - 5 * (g w - 1))
    Integrable (fun η : 𝕋 => I η) σ ∧ (∫ η : 𝕋, I η ∂σ) = 0 := by
  intro p e g Tr y θ R I
  let L := C.toContinuousLinearMap.adjoint
  have hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ := L.contDiff.comp_contDiffOn hU
  have he (w : 𝔽) : ⟪p w, c⟫ = y w :=
    ContinuousLinearMap.adjoint_inner_left C.toContinuousLinearMap c (U w)
  have hd (η : 𝕋) : fderiv ℝ (homExt p) η =
      L.comp (fderiv ℝ (homExt U) η) :=
    (L.hasFDerivAt.comp (η : 𝔽) (hasFDerivAt_homExt_sphere (d := 5) hU η.2)).fderiv
  have hr (η : 𝕋) :
      ⟪fderiv ℝ (homExt p) η (p η - g η • (η : 𝔽)), c⟫ = R η := by
    rw [hd, ContinuousLinearMap.comp_apply]
    exact ContinuousLinearMap.adjoint_inner_left C.toContinuousLinearMap c _
  have ht := self_adjacent_angular hp c
  change Integrable (fun η : 𝕋 =>
      ⟪fderiv ℝ (homExt p) η (p η - g η • (η : 𝔽)), c⟫ -
        (⟪p η, c⟫ - g η * θ η) + ⟪p η - (η : 𝔽), c⟫ * (Tr η - 5 * (g η - 1))) σ ∧
      (∫ η : 𝕋, ⟪fderiv ℝ (homExt p) η (p η - g η • (η : 𝔽)), c⟫ -
        (⟪p η, c⟫ - g η * θ η) + ⟪p η - (η : 𝔽), c⟫ * (Tr η - 5 * (g η - 1)) ∂σ) = 0 at ht
  simp only [hr, inner_sub_left, he] at ht
  exact ht

end HarmonicMap
