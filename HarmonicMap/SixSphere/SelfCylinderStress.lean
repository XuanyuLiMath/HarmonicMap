module

public import HarmonicMap.Defs.SixSphere
public import HarmonicMap.Link.Stress

/-!
# The stress identity in cylinder coordinates

III.2A.2, `main.tex` lines 10527–10563. Before passing to the displacement,
subtract the squared axial derivative from the weighted energy density.
The unit-direction stress identity then gives the coefficients in (Cyl).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The energy excess as the sum of the axial and angular contributions in (Cyl). -/
theorem self_cylinder_stress {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : 𝔼) (ha : ‖a‖ = 1) :
    let x := fun ξ : 𝕊 => ⟪(ξ : 𝔼), a⟫ ^ 2
    let G := fun ξ : 𝕊 => ‖conformalField u a ξ‖ ^ 2
    let A := fun ξ : 𝕊 => (1 - x ξ) * gradNormSq (homExt u) ξ - G ξ
    linkEnergy u - 25 / 4 = 3 / 4 * (∫ ξ, G ξ ∂μ) + 5 / 4 * ∫ ξ, A ξ - 5 ∂μ := by
  intro x G A
  let E := fun ξ : 𝕊 => gradNormSq (homExt u) ξ
  have hx : Continuous x := (continuous_subtype_val.inner continuous_const).pow 2
  have hE : Continuous E :=
    (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ
  have hc : Continuous fun ξ : 𝕊 => conformalField u a ξ :=
    (contDiffOn_conformalField hu.contDiffOn a).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ
  have iE : Integrable E μ := integrable_sphere_of_continuous 6 _ hE
  have iEx : Integrable (fun ξ => E ξ * x ξ) μ := integrable_sphere_of_continuous 6 _ (hE.mul hx)
  have iG : Integrable G μ := integrable_sphere_of_continuous 6 _ (hc.norm.pow 2)
  have iS : Integrable (fun ξ => E ξ - E ξ * x ξ) μ := iE.sub iEx
  have iA : Integrable (fun ξ => E ξ - E ξ * x ξ - G ξ) μ := iS.sub iG
  have hA (ξ : 𝕊) : A ξ - 5 = E ξ - E ξ * x ξ - G ξ - 5 := by unfold A E; ring
  have hs := conformalField_stress hu hharm a
  rw [ha, one_pow, one_mul] at hs
  norm_num at hs
  simp_rw [hA]
  rw [integral_sub iA (integrable_const _), integral_sub iS iG, integral_sub iE iEx,
    integral_const, probReal_univ, one_smul]
  unfold E x G linkEnergy
  linarith only [hs]

end HarmonicMap
