module

public import HarmonicMap.SixSphere.SelfAngularLaw
public import HarmonicMap.SixSphere.SelfAngularProjection
import HarmonicMap.SixSphere.SelfG17Zonal
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The affine projection of the angular average

III.2A.1, `main.tex` lines 10495–10516. The coefficients computed
on the original sphere are exactly the first two moments of the
angular average. No regularity of the field away from the sphere is used.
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

/-- The mean and squared norm of the centered squared height in its own law. -/
theorem self_angular_zonal (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let q := fun z : ℝ => z ^ 2 - 1 / 7
    IsProbabilityMeasure ν ∧ Integrable q ν ∧ Integrable (fun z => q z * q z) ν ∧
      (∫ z, q z ∂ν) = 0 ∧ (∫ z, q z * q z ∂ν) = 4 / 147 := by
  intro ν q
  let Z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
  have cz : Continuous Z := continuous_subtype_val.inner continuous_const
  have cq : Continuous q := (continuous_id.pow 2).sub continuous_const
  have hZ : AEMeasurable Z μ := cz.aemeasurable
  refine ⟨(Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance,
    (integrable_map_measure cq.aestronglyMeasurable hZ).mpr
      (integrable_sphere_of_continuous 6 _ (cq.comp cz)),
    (integrable_map_measure (cq.mul cq).aestronglyMeasurable hZ).mpr
      (integrable_sphere_of_continuous 6 _ ((cq.mul cq).comp cz)), ?_, ?_⟩
  · rw [integral_map hZ cq.aestronglyMeasurable]
    have hi : Integrable (fun ξ : 𝕊 => Z ξ ^ 2) μ :=
      integrable_sphere_of_continuous 6 _ (cz.pow 2)
    unfold q
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    simp only [Z, sq, sphere_inner_moment, real_inner_self_eq_norm_sq, ha]
    norm_num
  · exact (integral_map hZ (cq.mul cq).aestronglyMeasurable).trans (self_zonal_norm a ha)

/-- Projection of an angular average onto 1 and squared height. -/
theorem self_angular_affine {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (hz : ∀ y z, ⟪B y + (z : ℝ) • a, a⟫ = z)
    (f : 𝔼 → V) (hf : Continuous fun ξ : 𝕊 => f ξ) :
    let Z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let ν := (μ).map (fun ξ : 𝕊 => Z ξ)
    let q := fun z : ℝ => z ^ 2 - 1 / 7
    let F := fun z (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let U := fun z => ∫ η, f (F z η) ∂σ
    let m := ∫ ξ : 𝕊, f ξ ∂μ
    let b := (14 : ℝ) • ∫ ξ : 𝕊, q (Z ξ) • f ξ ∂μ
    let P := fun z => m + (21 / 8 * q z) • b
    (∫ z, U z - P z ∂ν) = 0 ∧ (∫ z, q z • (U z - P z) ∂ν) = 0 ∧
      (∫ z, ‖P z - m‖ ^ 2 ∂ν) = 3 / 16 * ‖b‖ ^ 2 := by
  intro Z ν q F U m b P
  have cz : Continuous fun ξ : 𝕊 => Z ξ := continuous_subtype_val.inner continuous_const
  have cq : Continuous q := (continuous_id.pow 2).sub continuous_const
  obtain ⟨hν, iq, iqq, hq, hqq⟩ := self_angular_zonal a ha
  obtain ⟨i₁, h₁⟩ := self_angular_fubini B a h ha p hp f
    (integrable_sphere_of_continuous 6 _ hf)
  obtain ⟨i₂, h₂⟩ := self_angular_fubini B a h ha p hp (fun ξ => q (Z ξ) • f ξ)
    (integrable_sphere_of_continuous 6 _ ((cq.comp cz).smul hf))
  have hF (z : ℝ) (η : 𝕋) : Z (F z η) = z := hz _ _
  have he (z : ℝ) : (∫ η, q (Z (F z η)) • f (F z η) ∂σ) = q z • U z := by
    simp only [hF, integral_smul, U]
  have iu : Integrable U ν := i₁.integral_prod_left
  have iqu : Integrable (fun z => q z • U z) ν :=
    i₂.integral_prod_left.congr (Filter.Eventually.of_forall he)
  have hm : m = ∫ z, U z ∂ν := h₁
  have hb : b = (14 : ℝ) • (∫ z, q z • U z ∂ν) :=
    congrArg ((14 : ℝ) • ·) (h₂.trans (integral_congr_ae (Filter.Eventually.of_forall he)))
  unfold P
  rw [hm, hb]
  exact self_angular_projection q iq iqq hq hqq U iu iqu

end HarmonicMap
