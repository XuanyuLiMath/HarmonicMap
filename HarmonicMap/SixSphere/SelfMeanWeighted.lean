module

public import HarmonicMap.Defs.ArrayPairing
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.Ring

/-!
# Height-weighted pairing of two fields

III.2B.1, `main.tex` lines 10935–10944 and 10966–10981. In the
seventh column both fields carry the height `y = u · b`. Testing the
harmonic equation against `y (v · w)` removes the terms containing
the derivative of the height.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem mean_weighted_product {y : 𝔼 → ℝ} {v w : 𝔼 → 𝔼}
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    (ξ : 𝕊) :
    gradInner (homExt fun x => y x • v x) (homExt fun x => y x • w x) ξ =
      y ξ ^ 2 * gradInner (homExt v) (homExt w) ξ +
        gradInner (homExt y) (homExt fun x => y x * ⟪v x, w x⟫) ξ := by
  have dy := hasFDerivAt_homExt_sphere hy ξ.2
  have ds {g : 𝔼 → 𝔼} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (a : 𝔼) :
      fderiv ℝ (homExt fun x => y x • g x) ξ a =
        y ξ • fderiv ℝ (homExt g) ξ a + fderiv ℝ (homExt y) ξ a • g ξ := by
    have dg := hasFDerivAt_homExt_sphere hg ξ.2
    refine (congrArg (fun T => T a) (dy.fun_smul dg).fderiv).trans ?_
    simp only [homExt_apply_sphere y ξ.2, homExt_apply_sphere g ξ.2, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply]
  have dp (a : 𝔼) : fderiv ℝ (homExt fun x => y x * ⟪v x, w x⟫) ξ a =
      y ξ * (⟪fderiv ℝ (homExt v) ξ a, w ξ⟫ + ⟪v ξ, fderiv ℝ (homExt w) ξ a⟫) +
        ⟪v ξ, w ξ⟫ * fderiv ℝ (homExt y) ξ a := by
    have dv := hasFDerivAt_homExt_sphere hv ξ.2
    have dw := hasFDerivAt_homExt_sphere hw ξ.2
    refine (congrArg (fun T => T a) (dy.mul (dv.inner ℝ dw)).fderiv).trans ?_
    simp only [homExt_apply_sphere y ξ.2, homExt_apply_sphere v ξ.2,
      homExt_apply_sphere w ξ.2, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
    ring
  simp only [gradInner, ds hv, ds hw, dp, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Polarized height identity for the shifted Jacobi form. -/
theorem self_mean_weighted {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) (b : 𝔼)
    {v w : 𝔼 → 𝔼} (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ)
    (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) :
    shiftedJacobiBilin h u (fun ξ => (⟪u ξ, b⟫ : ℝ) • v ξ) (fun ξ => (⟪u ξ, b⟫ : ℝ) • w ξ) =
      ∫ ξ : 𝕊, ⟪u ξ, b⟫ ^ 2 * (gradInner (homExt v) (homExt w) ξ + h * ⟪v ξ, w ξ⟫) ∂μ := by
  let y := fun x => (⟪u x, b⟫ : ℝ)
  let ψ := fun x => y x * ⟪v x, w x⟫
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ := hy.mul (hv.inner ℝ hw)
  have cy := continuous_sphere_restrict hy.continuousOn
  have cv := continuous_sphere_restrict hv.continuousOn
  have cw := continuous_sphere_restrict hw.continuousOn
  have cg : Continuous (fun ξ : 𝕊 => gradInner (homExt v) (homExt w) ξ) :=
    (continuousOn_gradInner hv hw isOpen_compl_singleton).comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  let D := fun ξ : 𝕊 => y ξ ^ 2 * (gradInner (homExt v) (homExt w) ξ + h * ⟪v ξ, w ξ⟫)
  have iD : Integrable D μ := integrable_sphere_of_continuous 6 _
    ((cy.pow 2).mul (cg.add (continuous_const.mul (cv.inner cw))))
  have iψ : Integrable (fun ξ : 𝕊 => gradInner (homExt y) (homExt ψ) ξ +
      (0 - gradNormSq (homExt u) ξ) * (y ξ * ψ ξ)) μ := by
    refine (integrable_shiftedJacobiBilin 0 hu.contDiffOn hy hψ).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm (ψ ξ)]
  have hz : scalarJacobiBilin 0 u y ψ = 0 := by
    unfold y
    rw [scalarJacobiBilin_const hu hharm 0 b hψ, zero_mul]
  change shiftedJacobiBilin h u (fun x => y x • v x) (fun x => y x • w x) = ∫ ξ, D ξ ∂μ
  rw [← add_zero (∫ ξ, D ξ ∂μ), ← hz, scalarJacobiBilin, ← integral_add iD iψ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [mean_weighted_product hy hv hw ξ, D, ψ, real_inner_smul_left, real_inner_smul_right]
  ring

end HarmonicMap
