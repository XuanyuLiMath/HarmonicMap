module

public import HarmonicMap.Defs.SelfCyl
public import HarmonicMap.Defs.SelfZonal
import HarmonicMap.SixSphere.SelfCylEnergy
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfZonalBasic
import HarmonicMap.Link.DegreeMass
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Sphere.ParityParts

/-!
# Angular means and height coefficients

III.2A.1 and III.4E.3 of `main.tex`. On each latitude the projection
onto angular constants has squared norm equal to the squared mean.
Integrating against a height polynomial gives the corresponding
round zonal coefficient.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

private theorem cyl_mean_regular {u : 𝔼 → ℝ} (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (U : ℝ → 𝓗) :
    let X := fun (t : ℝ) (w : 𝔽) => B (Real.sqrt (1 - t ^ 2) • w) + t • a
    let F := fun t => ∫ η : 𝕋, u (X t η) ∂σ
    (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(U t) =ᵐ[σ] fun η : 𝕋 => u (X t η)) →
    ContinuousOn F (Icc (-1) 1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ‖(sphericalHarmonic 5 0).starProjection (U t)‖ ^ 2 = F t ^ 2 := by
  intro X F hU
  have hr (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : Real.sqrt (1 - t ^ 2) ^ 2 + t ^ 2 = 1 := by
    have hs := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))
    rw [Real.sq_sqrt hs, sub_add_cancel]
  constructor
  · let K := Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)
    let G := fun q : ℝ × 𝕋 => X q.1 q.2
    have cG : Continuous G := self_angular_map_continuous B a
    have hG (q) (hq : q ∈ K) : G q ∈ sphere (0 : 𝔼) 1 :=
      ((self_cyl_smooth hu B a h ha _ _ (hr q.1 hq.1)).2 q.2 q.2.2).1
    have hm : MapsTo G K {0}ᶜ := fun q hq => ne_of_mem_sphere (hG q hq) one_ne_zero
    apply self_aw_mean (g := fun t (η : 𝕋) => u (X t η))
    exact (hu.continuousOn.comp cG.continuousOn hm).congr fun q hq =>
      (homExt_apply_sphere u (hG q hq)).symm
  · intro t ht
    have hs : ContDiffOn ℝ ∞ (homExt fun w => u (X t w)) {0}ᶜ :=
      (self_cyl_smooth hu B a h ha _ _ (hr t ht)).1
    have hm := harmonicComponentSq_zero (d := 5) hs
    rw [harmonicComponentSq_eq_normSq, harmonicProj_of_ae_eq (hU t ht).symm] at hm
    exact hm

/-- The continuous angular mean has the round zonal coefficients. -/
theorem self_cyl_mean {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ‖(sphericalHarmonic 5 0).starProjection (U t)‖ ^ 2 = F t ^ 2) ∧
      ∀ j, selfZonalCoeff ν F j = ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * φ ξ ∂μ := by
  intro a ν
  obtain ⟨u, hu, hφ, hU⟩ := h
  obtain ⟨B, P, hB, h, -, hp, -, hz, -⟩ := self_angular_coordinates e
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  let X := fun (t : ℝ) (w : 𝔽) => B (Real.sqrt (1 - t ^ 2) • w) + t • a
  let F := fun t => ∫ η : 𝕋, u (X t η) ∂σ
  have hr (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ⇑(U t) =ᵐ[σ] fun η : 𝕋 => u (X t η) := by
    simp only [X, hB]
    exact hU t ht
  obtain ⟨cf, hm⟩ := cyl_mean_regular hu B a h ha U hr
  refine ⟨F, cf, hm, fun j => ?_⟩
  let G := fun ξ : 𝔼 => selfZonal j ⟪ξ, a⟫ * u ξ
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.continuousOn
  have cz : Continuous fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cg : Continuous fun ξ : 𝕊 => G ξ := ((self_zonal_continuous j).comp cz).mul cu
  have hi := (self_angular_fubini B a h ha P hp G (integrable_sphere_of_continuous 6 _ cg)).2
  have he : (∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * φ ξ ∂μ) = ∫ ξ : 𝕊, G ξ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hφ] with ξ hξ
    rw [hξ]
  rw [he, hi]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  change selfZonal j t * F t = ∫ η : 𝕋, G (X t η) ∂σ
  unfold F
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  have hX : ⟪X t η, a⟫ = t := hz _ _
  exact congrArg (fun z => selfZonal j z * u (X t η)) hX.symm

end HarmonicMap
