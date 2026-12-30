module

public import HarmonicMap.SixSphere.SelfAngularSplit
import HarmonicMap.SixSphere.SelfAngularContinuous
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product law for the angular parametrization

III.2A.1, `main.tex` lines 10425–10445. Identify the two measures on
the ambient space by bounded continuous test functions. This also gives the
formula for measurable, integrable fields with singularities at the poles.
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

/-- The angular parametrization is continuous even at a collapsed slice. -/
theorem self_angular_map_continuous (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) :
    Continuous fun q : ℝ × 𝕋 =>
      B (Real.sqrt (1 - q.1 ^ 2) • (q.2 : 𝔽)) + q.1 • a := by
  have hr : Continuous fun q : ℝ × 𝕋 => Real.sqrt (1 - q.1 ^ 2) :=
    (continuous_const.sub (continuous_fst.pow 2)).sqrt
  exact (B.continuous.comp (hr.smul (continuous_subtype_val.comp continuous_snd))).add
    (continuous_fst.smul continuous_const)

/-- The sphere measure is the image of the product of height and angular probability. -/
theorem self_angular_law (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun q : ℝ × 𝕋 => B (Real.sqrt (1 - q.1 ^ 2) • (q.2 : 𝔽)) + q.1 • a
    (μ).map (fun ξ : 𝕊 => (ξ : 𝔼)) = (ν.prod σ).map F := by
  intro ν F
  let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
  have cz : Continuous z := continuous_subtype_val.inner continuous_const
  have cF : Continuous F := self_angular_map_continuous B a
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hi : Integrable (fun q => f (F q)) (ν.prod σ) :=
    (integrable_const ‖f‖).mono' (f.continuous.comp cF).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => f.norm_coe_le_norm (F q))
  rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map cF.aemeasurable f.continuous.aestronglyMeasurable, integral_prod _ hi]
  have cg := self_angular_continuous B a f f.continuous
  exact (self_angular_split B a h ha p hp f f.continuous).trans
    ((self_signed_height a ha _ cg.continuousOn).symm.trans
      (integral_map cz.aemeasurable cg.aestronglyMeasurable).symm)

/-- Transfer an integrable field to the product law and integrate in angle first. -/
theorem self_angular_fubini {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (f : 𝔼 → V) (hi : Integrable (fun ξ : 𝕊 => f ξ) μ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun q : ℝ × 𝕋 => B (Real.sqrt (1 - q.1 ^ 2) • (q.2 : 𝔽)) + q.1 • a
    Integrable (f ∘ F) (ν.prod σ) ∧
      (∫ ξ : 𝕊, f ξ ∂μ) = ∫ z, ∫ ω, f (F (z, ω)) ∂σ ∂ν := by
  intro ν F
  have cF : Continuous F := self_angular_map_continuous B a
  have hm : (μ).map (fun ξ : 𝕊 => (ξ : 𝔼)) = (ν.prod σ).map F :=
    self_angular_law B a h ha p hp
  have he : MeasurableEmbedding (fun ξ : 𝕊 => (ξ : 𝔼)) :=
    MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet
  have h₁ : Integrable f ((μ).map (fun ξ : 𝕊 => (ξ : 𝔼))) :=
    he.integrable_map_iff.mpr hi
  rw [hm] at h₁
  have h₂ := h₁.comp_aemeasurable cF.aemeasurable
  refine ⟨h₂, ?_⟩
  refine Eq.trans ?_ (integral_prod _ h₂)
  rw [← he.integral_map f, hm]
  exact integral_map cF.aemeasurable h₁.aestronglyMeasurable

end HarmonicMap
