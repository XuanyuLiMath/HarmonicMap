module

public import HarmonicMap.Link.ColumnForms
public import HarmonicMap.Sphere.OddTestFunction
import HarmonicMap.Sphere.GradPairing
import Mathlib.Tactic.Ring

/-!
# Weighted height entry for the strong projection

III.2B.2, `main.tex` lines 11023–11033. Interchange the coordinate
and the target height in the scalar form. Their mixed derivatives
cancel, so the only remaining height derivative is its squared norm.
-/

open Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The tangential gradient of a coordinate has the squared length of its projection. -/
theorem self_jc_column_gradient (c : 𝔼) (ξ : 𝕊) :
    gradNormSq (homExt fun x : 𝔼 => (⟪x, c⟫ : ℝ)) ξ = ‖c‖ ^ 2 - ⟪(ξ : 𝔼), c⟫ ^ 2 := by
  rw [← gradInner_self, gradInner_homExt_inner_right (contDiffOn_homExt_inner_left c) c ξ.2]
  have he : (fun x : 𝔼 => innerSL ℝ c x) = fun x => (⟪x, c⟫ : ℝ) := by
    funext x
    rw [innerSL_apply_apply, real_inner_comm]
  have hd := conformalField_clm (d := 6) (innerSL ℝ c) c ξ.2
  rw [conformalField, he, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul,
    real_inner_self_eq_norm_sq, real_inner_comm (ξ : 𝔼) c] at hd
  rw [hd, sq (⟪(ξ : 𝔼), c⟫ : ℝ)]

private theorem jc_column_product {f y : 𝔼 → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (ξ : 𝕊) :
    gradInner (homExt f) (homExt fun x => y x ^ 2 * f x) ξ =
      gradInner (homExt y) (homExt fun x => f x ^ 2 * y x) ξ +
        y ξ ^ 2 * gradNormSq (homExt f) ξ - f ξ ^ 2 * gradNormSq (homExt y) ξ := by
  have hyy : ContDiffOn ℝ ∞ (homExt fun x => y x * y x) {0}ᶜ := hy.mul hy
  have hff : ContDiffOn ℝ ∞ (homExt fun x => f x * f x) {0}ᶜ := hf.mul hf
  simp only [sq]
  rw [gradInner_comm (homExt f), gradInner_comm (homExt y),
    gradInner_mul_left_sphere hyy hf ξ.2, gradInner_mul_left_sphere hff hy ξ.2,
    gradInner_mul_left_sphere hy hy ξ.2, gradInner_mul_left_sphere hf hf ξ.2,
    gradInner_self, gradInner_self, gradInner_comm (homExt y) (homExt f)]
  ring

/-- Evaluate the mixed scalar term without the potential of the link. -/
theorem self_jc_column_weight {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b c : 𝔼) :
    let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    scalarJacobiBilin (hShift 6) u f (fun ξ => y ξ ^ 2 * f ξ) =
      ∫ ξ : 𝕊, y ξ ^ 2 * (‖c‖ ^ 2 + 5.25 * f ξ ^ 2) -
        f ξ ^ 2 * gradNormSq (homExt y) ξ ∂μ := by
  intro f y
  let ψ := fun x => f x ^ 2 * y x
  let R := fun ξ : 𝕊 => y ξ ^ 2 * (‖c‖ ^ 2 + 5.25 * f ξ ^ 2) -
    f ξ ^ 2 * gradNormSq (homExt y) ξ
  have hf := contDiffOn_homExt_inner_left c
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ := (hf.pow 2).mul hy
  have hz : scalarJacobiBilin 0 u y ψ = 0 := by
    rw [scalarJacobiBilin_const hu hharm 0 b hψ, zero_mul]
  have iψ : Integrable (fun ξ : 𝕊 => gradInner (homExt y) (homExt ψ) ξ +
      (0 - gradNormSq (homExt u) ξ) * (y ξ * ψ ξ)) μ := by
    refine (integrable_shiftedJacobiBilin 0 hu.contDiffOn hy hψ).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp [mul_comm]
  have cx : Continuous fun ξ : 𝕊 => f ξ ^ 2 := (continuous_sphere_restrict hf.continuousOn).pow 2
  have cy := (continuous_sphere_restrict hy.continuousOn).pow 2
  have cd : Continuous fun ξ : 𝕊 => gradNormSq (homExt y) ξ :=
    (continuousOn_gradNormSq hy).comp_continuous continuous_subtype_val
      fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have iR : Integrable R μ := integrable_sphere_of_continuous 6 _
    ((cy.mul (continuous_const.add (continuous_const.mul cx))).sub (cx.mul cd))
  change scalarJacobiBilin (hShift 6) u f (fun ξ => y ξ ^ 2 * f ξ) = ∫ ξ, R ξ ∂μ
  rw [← add_zero (∫ ξ, R ξ ∂μ), ← hz, scalarJacobiBilin, scalarJacobiBilin, ← integral_add iR iψ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  have hgrad : gradNormSq (homExt f) ξ = ‖c‖ ^ 2 - f ξ ^ 2 := self_jc_column_gradient c ξ
  rw [jc_column_product (f := f) hf hy ξ, hgrad, show hShift 6 = 6.25 by norm_num [hShift]]
  unfold R ψ
  ring

end HarmonicMap
