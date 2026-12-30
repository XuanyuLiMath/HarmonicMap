module

public import HarmonicMap.SixSphere.SelfCylinderVariation
public import HarmonicMap.SixSphere.SelfCylinderDerivative
import HarmonicMap.Sphere.Moments

/-!
# Weighted stress on the cylinder

III.2A.2, `main.tex` lines 10556–10574. The variation and the
integration-by-parts weight are smooth across the poles. Their difference
eliminates the derivative of the energy density.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem cylinder_centered (a : 𝔼) (ha : ‖a‖ = 1) :
    let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
    Integrable (fun ξ => 1 - 7 * z ξ ^ 2) μ ∧ (∫ ξ, 1 - 7 * z ξ ^ 2 ∂μ) = 0 := by
  intro z
  have cz : Continuous z := continuous_subtype_val.inner continuous_const
  have hi : Integrable (fun ξ => 7 * z ξ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (continuous_const.mul (cz.pow 2))
  refine ⟨(integrable_const _).sub hi, ?_⟩
  rw [integral_sub (integrable_const _) hi, integral_const_mul,
    integral_const, probReal_univ, one_smul]
  simp only [z, sq, sphere_inner_moment, real_inner_self_eq_norm_sq, ha]
  norm_num

/-- The stress identity (2A.1) before changing to the angular displacement. -/
theorem self_cylinder_weighted {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : 𝔼) (ha : ‖a‖ = 1) :
    let x := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) ^ 2
    let G := fun ξ : 𝕊 => ‖conformalField u a ξ‖ ^ 2
    let A := fun ξ : 𝕊 => (1 - x ξ) * gradNormSq (homExt u) ξ - G ξ
    (∫ ξ, (1 - 7 * x ξ) * (A ξ - 5) - (1 + x ξ) * G ξ ∂μ) = 0 := by
  intro x G A
  let z := fun y : 𝔼 => (⟪y, a⟫ : ℝ)
  let g := fun y => (1 - z y ^ 2) * (z y * gradNormSq (homExt u) y)
  let W := fun y => (1 - z y ^ 2) • (z y • conformalField u a y)
  have cz : ContDiffOn ℝ ∞ z {0}ᶜ := (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have cg : ContDiffOn ℝ ∞ g {0}ᶜ := (contDiffOn_const.sub (cz.pow 2)).mul
    (cz.mul (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton))
  have cw : ContDiffOn ℝ ∞ W {0}ᶜ := (contDiffOn_const.sub (cz.pow 2)).smul
    (cz.smul (contDiffOn_conformalField hu.contDiffOn a))
  have hg := contDiffOn_homExt_of_contDiffOn cg
  have hw := contDiffOn_homExt_of_contDiffOn cw
  have hg' := sphere_integral_fderiv_homExt_apply hg a
  have hw' := sphere_green_identity 6 u W hu.contDiffOn hw
  have hzero (ξ : 𝕊) : ⟪Δ (homExt u) ξ, W ξ⟫ = 0 := by
    have hU : homExt u ξ = u ξ := by simp [homExt]
    unfold W
    rw [eq_neg_of_add_eq_zero_left (hharm ξ ξ.property), hU, inner_neg_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      (conformalField_isLinkVariation hu a).2 ξ ξ.property]
    ring
  simp only [hzero, integral_zero, neg_zero] at hw'
  have i₁ : Integrable (fun ξ : 𝕊 => fderiv ℝ (homExt g) ξ a) μ :=
    integrable_sphere_of_continuousOn 6 _
      ((hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
        continuousOn_const)
  have i₂ : Integrable (fun ξ : 𝕊 => z ξ * g ξ) μ :=
    integrable_sphere_of_continuousOn 6 _ (cz.continuousOn.mul cg.continuousOn)
  have i₃ : Integrable (fun ξ : 𝕊 => gradInner (homExt u) (homExt W) ξ) μ :=
    integrable_sphere_of_continuousOn 6 _
      (continuousOn_gradInner hu.contDiffOn hw isOpen_compl_singleton)
  obtain ⟨i₄, h₄⟩ := cylinder_centered a ha
  have he (ξ : 𝕊) : (1 - 7 * x ξ) * (A ξ - 5) - (1 + x ξ) * G ξ =
      fderiv ℝ (homExt g) ξ a - 6 * (z ξ * g ξ) -
        2 * gradInner (homExt u) (homExt W) ξ - 5 * (1 - 7 * x ξ) := by
    unfold A G x W g z
    rw [self_cylinder_derivative hu a ha ξ.property, self_cylinder_variation hu a ξ.property]
    ring
  have ij : Integrable (fun ξ : 𝕊 => fderiv ℝ (homExt g) ξ a - 6 * (z ξ * g ξ)) μ :=
    i₁.sub (i₂.const_mul 6)
  have ik : Integrable (fun ξ : 𝕊 => fderiv ℝ (homExt g) ξ a - 6 * (z ξ * g ξ) -
      2 * gradInner (homExt u) (homExt W) ξ) μ := ij.sub (i₃.const_mul 2)
  rw [integral_congr_ae (Filter.Eventually.of_forall he),
    integral_sub ik (i₄.const_mul 5),
    integral_sub ij (i₃.const_mul 2),
    integral_sub i₁ (i₂.const_mul 6), integral_const_mul, integral_const_mul,
    integral_const_mul, hg', hw', h₄]
  unfold z
  norm_num

end HarmonicMap
