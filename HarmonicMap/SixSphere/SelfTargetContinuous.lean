module

public import HarmonicMap.SixSphere.SelfTargetProfile

/-!
# Continuity of the two rotation densities

III.2A.2, `main.tex` lines 10572–10599. Including one power of the radius
in each density removes the angular coordinate singularities.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Continuity on the full sphere, including the poles. -/
theorem self_target_continuous {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a b : 𝔼) (T : 𝔼 →L[ℝ] 𝔼) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let τ := fun x => (⟪u x, T x⟫ : ℝ)
    let y := fun x => (⟪u x, b⟫ : ℝ)
    let Y := fun x => (⟪conformalField u a x, b⟫ : ℝ)
    let J := fun x => τ x * Y x - y x * ⟪conformalField u a x, T x⟫
    let L := fun x => 2 * (1 - z x ^ 2) * ⟪conformalField u (T.adjoint (u x)) x, b⟫ +
      2 * z x * τ x * Y x - 5 * τ x * y x
    Continuous (fun ξ : 𝕊 => J ξ) ∧ Continuous (fun ξ : 𝕊 => L ξ) := by
  intro z τ y Y J L
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cz : Continuous fun ξ : 𝕊 => z ξ := continuous_subtype_val.inner continuous_const
  have ct : Continuous fun ξ : 𝕊 => T ξ := T.continuous.comp continuous_subtype_val
  have cτ : Continuous fun ξ : 𝕊 => τ ξ := cu.inner ct
  have cy : Continuous fun ξ : 𝕊 => y ξ := cu.inner continuous_const
  have cd : Continuous fun ξ : 𝕊 => fderiv ℝ (homExt u) ξ :=
    (hu.contDiffOn.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
      (by simp)).comp_continuous continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ
  have cY : Continuous fun ξ : 𝕊 => Y ξ :=
    (cd.clm_apply continuous_const).inner continuous_const
  have cD : Continuous fun ξ : 𝕊 => (⟪conformalField u (T.adjoint (u ξ)) ξ, b⟫ : ℝ) :=
    (cd.clm_apply (T.adjoint.continuous.comp cu)).inner continuous_const
  refine ⟨(cτ.mul cY).sub (cy.mul ((cd.clm_apply continuous_const).inner ct)), ?_⟩
  exact (((continuous_const.mul (continuous_const.sub (cz.pow 2))).mul cD).add
    (((continuous_const.mul cz).mul cτ).mul cY)).sub ((continuous_const.mul cτ).mul cy)

end HarmonicMap
