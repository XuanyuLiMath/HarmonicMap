module

public import HarmonicMap.SixSphere.SelfHeightTransfer
public import HarmonicMap.SixSphere.SelfHeightMoments
import HarmonicMap.Sphere.Isometry
import Mathlib.Tactic.Ring

/-!
# The signed height marginal on the six-sphere

III.2A.1, `main.tex` lines 10425–10445. Antipodal symmetry on the sphere
and reflection of the interval reduce the signed height formula to the
moments of the squared height. Clipping the argument outside the interval
allows a test function continuous only on the closed interval.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem signed_height_sphere (a : 𝔼) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ ξ, (2 : ℝ)⁻¹ * (g ⟪(ξ : 𝔼), a⟫ + g (-⟪(ξ : 𝔼), a⟫)) ∂μ) =
      ∫ ξ, g ⟪(ξ : 𝔼), a⟫ ∂μ := by
  let R := LinearIsometryEquiv.neg ℝ (E := 𝔼)
  let F := fun ξ : 𝔼 => g ⟪ξ, a⟫
  have hR (ξ : 𝔼) : F (R ξ) = g (-⟪ξ, a⟫) := by
    change g ⟪-ξ, a⟫ = _
    rw [inner_neg_left]
  have hc : Continuous fun ξ : 𝕊 => F ξ :=
    hg.comp (continuous_subtype_val.inner continuous_const)
  have hi := integrable_sphere_of_continuous 6 _ hc
  have hi' := (integrable_comp_isometry_iff R F).mpr hi
  simp_rw [← hR]
  change (∫ ξ, (2 : ℝ)⁻¹ * (F ξ + F (R ξ)) ∂μ) = ∫ ξ, F ξ ∂μ
  rw [integral_const_mul, integral_add hi hi', sphere_integral_comp_isometry R F]
  ring

private theorem signed_height_interval {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ z in (-1 : ℝ)..1, (2 : ℝ)⁻¹ * (g z + g (-z)) * (1 - z ^ 2) ^ 2) =
      ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ 2 * g z := by
  let F := fun z : ℝ => (1 - z ^ 2) ^ 2 * g z
  have hc : Continuous F := ((continuous_const.sub (continuous_id.pow 2)).pow 2).mul hg
  have hi : IntervalIntegrable F volume (-1) 1 := hc.intervalIntegrable _ _
  have hi' : IntervalIntegrable (fun z => F (-z)) volume (-1) 1 :=
    (hc.comp continuous_id.neg).intervalIntegrable _ _
  have he (z : ℝ) : (2 : ℝ)⁻¹ * (g z + g (-z)) * (1 - z ^ 2) ^ 2 =
      (2 : ℝ)⁻¹ * (F z + F (-z)) := by
    unfold F
    rw [neg_sq]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi hi',
    intervalIntegral.integral_comp_neg F, neg_neg]
  unfold F
  ring

private theorem signed_height_continuous (a : 𝔼) (ha : ‖a‖ = 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ ξ, g ⟪(ξ : 𝔼), a⟫ ∂μ) =
      (15 / 16 : ℝ) * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ 2 * g z := by
  let X := fun ξ : 𝕊 => ⟪(ξ : 𝔼), a⟫ ^ 2
  have : CompactSpace 𝕊 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hx : Continuous X := (continuous_subtype_val.inner continuous_const).pow 2
  have hx' (ξ : 𝕊) : X ξ ∈ Set.Icc (0 : ℝ) 1 := by
    have h := abs_real_inner_le_norm (ξ : 𝔼) a
    rw [ha, mem_sphere_zero_iff_norm.mp ξ.property, one_mul] at h
    refine ⟨sq_nonneg _, ?_⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  let f := fun s => (2 : ℝ)⁻¹ * (g (Real.sqrt s) + g (-Real.sqrt s))
  have hf : Continuous f := continuous_const.mul
    ((hg.comp Real.continuous_sqrt).add (hg.comp Real.continuous_sqrt.neg))
  have he (z : ℝ) : f (z ^ 2) = (2 : ℝ)⁻¹ * (g z + g (-z)) := by
    unfold f
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
    · rw [abs_of_nonpos hz, neg_neg, add_comm]
  have h := self_height_transfer hx hx' (self_height_moments a ha) hf
  simp only [X, he, signed_height_sphere a hg, signed_height_interval hg] at h
  exact h

/-- A signed height in any unit direction has density `15/16 * (1-z²)²` on `[-1, 1]`. -/
theorem self_signed_height (a : 𝔼) (ha : ‖a‖ = 1) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc (-1) 1)) :
    (∫ ξ, g ⟪(ξ : 𝔼), a⟫ ∂μ) =
      (15 / 16 : ℝ) * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ 2 * g z := by
  let r := fun z : ℝ => max (-1) (min z 1)
  have hr : Continuous r := continuous_const.max (continuous_id.min continuous_const)
  have hr' (z : ℝ) : r z ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have he (z : ℝ) (hz : z ∈ Set.Icc (-1 : ℝ) 1) : (g ∘ r) z = g z := by
    rw [Function.comp_apply, show r z = z by
      unfold r
      rw [min_eq_left hz.2, max_eq_right hz.1]]
  refine Eq.trans ?_ ((signed_height_continuous a ha (hg.comp_continuous hr hr')).trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => (he _ ?_).symm)
    have h := abs_real_inner_le_norm (ξ : 𝔼) a
    rw [ha, mem_sphere_zero_iff_norm.mp ξ.property, one_mul] at h
    exact abs_le.mp h
  · apply congrArg ((15 / 16 : ℝ) * ·)
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
    rw [he z hz]

end HarmonicMap
