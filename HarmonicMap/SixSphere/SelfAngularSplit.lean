module

public import HarmonicMap.SixSphere.SelfAngularOrbit
public import HarmonicMap.SixSphere.SelfAngularFrame
public import HarmonicMap.SixSphere.SelfSignedHeight
import HarmonicMap.SixSphere.SelfAngularContinuous
import HarmonicMap.SixSphere.SelfAngularRotate
import HarmonicMap.Sphere.Isometry
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Splitting the six-sphere into angular slices

III.2A.1, `main.tex` lines 10425–10445. Average rotations that fix the
height axis, then apply the signed height law to the angular integral.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓖" => unitary (𝔽 →L[ℝ] 𝔽)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

private theorem angular_projection_continuous (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a) : Continuous p := by
  apply B.isometry.isEmbedding.continuous_iff.mpr
  have h : B ∘ p = fun ξ => ξ - (⟪ξ, a⟫ : ℝ) • a := by
    funext ξ
    exact (sub_eq_iff_eq_add.mpr (hp ξ)).symm
  rw [h]
  have hc : Continuous (fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)) := continuous_id.inner continuous_const
  exact continuous_id.sub (hc.smul (continuous_const (y := a)))

/-- The probability on the six-sphere is the signed height law times the
angular probability, pushed forward by the frame parametrization. -/
theorem self_angular_split (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ y, ⟪B y, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (p : 𝔼 → 𝔽) (hp : ∀ ξ, ξ = B (p ξ) + (⟪ξ, a⟫ : ℝ) • a)
    (f : 𝔼 → ℝ) (hf : Continuous f) :
    (∫ ξ, f (ξ : 𝔼) ∂μ) = (15 / 16 : ℝ) * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ 2 *
      ∫ ω, f (B (Real.sqrt (1 - z ^ 2) • (ω : 𝔽)) + z • a) ∂σ := by
  let := self_angular_group_compact
  obtain ⟨ν, hν, hr⟩ := self_angular_haar
  let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
  let G := fun (R : 𝓖) (ξ : 𝕊) => f (B ((R : 𝔽 →L[ℝ] 𝔽) (p ξ)) + z ξ • a)
  let g := fun t : ℝ => ∫ ω, f (B (Real.sqrt (1 - t ^ 2) • (ω : 𝔽)) + t • a) ∂σ
  have cp := angular_projection_continuous B a p hp
  have cz : Continuous z := continuous_subtype_val.inner continuous_const
  have cG : Continuous (Function.uncurry G) :=
    hf.comp ((B.continuous.comp ((continuous_subtype_val.comp continuous_fst).clm_apply
      (cp.comp (continuous_subtype_val.comp continuous_snd)))).add
        ((cz.comp continuous_snd).smul continuous_const))
  have hi : Integrable (Function.uncurry G) (ν.prod μ) :=
    cG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hR (R : 𝓖) : (∫ ξ, G R ξ ∂μ) = ∫ ξ, f (ξ : 𝔼) ∂μ := by
    obtain ⟨A, hA⟩ := self_angular_rotate B a h ha p hp (Unitary.linearIsometryEquiv R)
    refine Eq.trans ?_ (sphere_integral_comp_isometry (d := 6) A f)
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => congrArg f (hA ξ).symm)
  have hξ (ξ : 𝕊) : (∫ R, G R ξ ∂ν) = g (z ξ) := by
    have he : ‖p ξ‖ ^ 2 + z ξ ^ 2 = 1 := by
      rw [← self_angular_norm B a h ha, show B (p ξ) + z ξ • a = (ξ : 𝔼) from (hp ξ).symm,
          mem_sphere_zero_iff_norm.mp ξ.property, one_pow]
    have hy : Real.sqrt (1 - z ξ ^ 2) = ‖p ξ‖ :=
      (congrArg Real.sqrt (sub_eq_iff_eq_add.mpr he.symm)).trans (Real.sqrt_sq (norm_nonneg _))
    unfold g
    rw [hy]
    exact self_angular_scaled ν (fun y => f (B y + z ξ • a))
      (hf.comp (B.continuous.add continuous_const)) (p ξ)
  have hs := integral_integral_swap hi
  simp only [hR, hξ, integral_const, probReal_univ, one_smul] at hs
  exact hs.trans (self_signed_height a ha g (self_angular_continuous B a f hf).continuousOn)

end HarmonicMap
