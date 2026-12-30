module

public import HarmonicMap.SixSphere.SelfTrialStress
public import HarmonicMap.SixSphere.SelfCylinderStress
public import HarmonicMap.SixSphere.SelfCylinderWeighted

/-!
# Cylinder contribution to the trial form on the sphere

III.2A.3–4, `main.tex` lines 10712–10734 and 10784–10791. Apply (Cyl)
and (2A.1) to the two energy densities before taking angular averages.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The derivative terms with coefficients A and B in (W7), in ambient coordinates. -/
theorem self_trial_cylinder {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a : 𝔼) (ha : ‖a‖ = 1) (C₀ c m₀ δ : ℝ) :
    let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
    let G := fun ξ : 𝕊 => ‖conformalField u a ξ‖ ^ 2
    let J := fun ξ : 𝕊 => (1 - z ξ ^ 2) * gradNormSq (homExt u) ξ - G ξ - 5
    let A := fun ξ => 5 / 4 * C₀ + m₀ * (1 - 7 * z ξ ^ 2)
    let Bc := 3 / 4 * C₀ + δ * c ^ 2 - 2 * m₀
    let B := fun ξ => Bc + m₀ * (1 - z ξ ^ 2)
    Integrable (fun ξ => B ξ * G ξ + A ξ * J ξ) μ ∧
      C₀ * (linkEnergy u - 25 / 4) + δ * c ^ 2 * (∫ ξ, G ξ ∂μ) =
        ∫ ξ, B ξ * G ξ + A ξ * J ξ ∂μ := by
  intro z G J
  have cx : Continuous (fun ξ => z ξ ^ 2) :=
    (continuous_subtype_val.inner continuous_const).pow 2
  have cE : Continuous (fun ξ : 𝕊 => gradNormSq (homExt u) ξ) :=
    (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ
  have cF : Continuous (fun ξ : 𝕊 => conformalField u a ξ) :=
    (contDiffOn_conformalField hu.contDiffOn a).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ
  have cG : Continuous G := cF.norm.pow 2
  have cJ : Continuous J := (((continuous_const.sub cx).mul cE).sub cG).sub continuous_const
  have iA : Integrable (fun ξ => (1 - 7 * z ξ ^ 2) * J ξ) μ :=
    integrable_sphere_of_continuous 6 _ ((continuous_const.sub (continuous_const.mul cx)).mul cJ)
  have iB : Integrable (fun ξ => (1 + z ξ ^ 2) * G ξ) μ :=
    integrable_sphere_of_continuous 6 _ ((continuous_const.add cx).mul cG)
  exact self_trial_stress z C₀ c m₀ δ
    (integrable_sphere_of_continuous 6 _ cG) (integrable_sphere_of_continuous 6 _ cJ)
    (integrable_sphere_of_continuous 6 _ (cx.mul cG))
    (integrable_sphere_of_continuous 6 _ (cx.mul cJ))
    (self_cylinder_stress hu hharm a ha)
    (sub_eq_zero.mp ((integral_sub iA iB).symm.trans (self_cylinder_weighted hu hharm a ha)))

end HarmonicMap
