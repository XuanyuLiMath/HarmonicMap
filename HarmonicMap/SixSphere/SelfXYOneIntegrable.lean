module

public import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Angular products and products of means in (XY1)

III.4C.1, `main.tex` lines 14643–14685. On the closed height
interval the parametrization is sphere-valued, so the means are
continuous even when the ambient functions are only continuous on
the sphere.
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

private theorem xy_one_slice_continuous (F : ℝ → 𝕋 → 𝔼) (hc : Continuous F.uncurry)
    (hs : ∀ z ∈ Icc (-1 : ℝ) 1, ∀ η, F z η ∈ sphere 0 1)
    (u : 𝔼 → ℝ) (hu : Continuous fun ξ : 𝕊 => u ξ) :
    ContinuousOn (fun z => ∫ η, u (F z η) ∂σ) (Icc (-1) 1) ∧
      ∀ z ∈ Icc (-1 : ℝ) 1, Continuous fun η => u (F z η) := by
  let J := Icc (-1 : ℝ) 1
  let G := fun (z : J) (η : 𝕋) => u (F z η)
  have cu : ContinuousOn u (sphere 0 1) := continuousOn_iff_continuous_domRestrict.mpr hu
  have cg : Continuous G.uncurry :=
    cu.comp_continuous (hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)) (fun q => hs _ q.1.property q.2)
  constructor
  · have ci := continuous_parametric_integral_of_continuous («μ» := σ) cg isCompact_univ
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous fun z : J => ∫ η, G z η ∂σ
    simpa only [setIntegral_univ] using ci
  · intro z hz
    exact cu.comp_continuous (hc.comp (continuous_const.prodMk continuous_id)) (hs z hz)

/-- Integrability and the angular Fubini identity for the two factors in (XY1). -/
theorem self_xy_one_integrable (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (f g : 𝔼 → ℝ) (hf : Continuous fun ξ : 𝕊 => f ξ) (hg : Continuous fun ξ : 𝕊 => g ξ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun (u : 𝔼 → ℝ) z => ∫ η, u (F z η) ∂σ
    Integrable (fun z => M f z * M g z) ν ∧ Integrable (M (fun x => f x * g x)) ν ∧
      (∫ ξ : 𝕊, f ξ * g ξ ∂μ) = (∫ z, M (fun x => f x * g x) z ∂ν) ∧
      ∀ᵐ z ∂ν, Continuous (fun η => f (F z η)) ∧ Continuous (fun η => g (F z η)) := by
  intro ν F M
  have hc : Continuous F.uncurry := self_angular_map_continuous B a
  have hs (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) (η : 𝕋) : F z η ∈ sphere 0 1 := by
    have hr : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    apply mem_sphere_zero_iff_norm.mpr
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold F
    rw [self_angular_norm B a h ha, norm_smul, mem_sphere_zero_iff_norm.mp η.2,
      mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr, sub_add_cancel, one_pow]
  obtain ⟨cf, sf⟩ := xy_one_slice_continuous F hc hs f hf
  obtain ⟨cg, sg⟩ := xy_one_slice_continuous F hc hs g hg
  obtain ⟨hi, he⟩ := self_angular_fubini B a h ha p hp (fun x => f x * g x)
    (integrable_sphere_of_continuous 6 _ (hf.mul hg))
  refine ⟨self_pair_integrable a ha (cf.mul cg), hi.integral_prod_left, he, ?_⟩
  filter_upwards [(self_angular_poles a ha).1] with z hz
  have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  exact ⟨sf z hz', sg z hz'⟩

end HarmonicMap
