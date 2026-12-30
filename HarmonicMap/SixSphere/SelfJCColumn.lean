module

public import HarmonicMap.Defs.ArrayPairing
import HarmonicMap.SixSphere.SelfJCColumnForm
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Ring

/-!
# Strong correction cost of the projected last target axis

III.2B.2, `main.tex` lines 11023–11033. The linear coordinate has
second moment `‖c‖² / 7`. The weighted height entry accounts for the
extra derivative term in the cost of the seventh column.
-/

open Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Cost of the last column of the projection multiplied by a linear coordinate. -/
theorem self_jc_column {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b c : 𝔼) (hb : ‖b‖ = 1) :
    let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let U := fun ξ => f ξ • u ξ
    shiftedJacobiForm (hShift 6) u (arrayColumn (d := 6) u U 0 b) =
      1.75 * ‖c‖ ^ 2 - (∫ ξ : 𝕊, gradNormSq (homExt u) ξ * f ξ ^ 2 ∂μ) +
        3 * (∫ ξ : 𝕊, f ξ ^ 2 * gradNormSq (homExt y) ξ ∂μ) +
        ∫ ξ : 𝕊, (1.75 * f ξ ^ 2 - 2 * ‖c‖ ^ 2) * y ξ ^ 2 ∂μ := by
  intro f y U
  have hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ := contDiffOn_homExt_inner_left c
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have cx : Continuous fun ξ : 𝕊 => f ξ ^ 2 :=
    (continuous_sphere_restrict hf.continuousOn).pow 2
  have cy := (continuous_sphere_restrict hy.continuousOn).pow 2
  have ce : Continuous fun ξ : 𝕊 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val
      fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have cd : Continuous fun ξ : 𝕊 => gradNormSq (homExt y) ξ :=
    (continuousOn_gradNormSq hy).comp_continuous continuous_subtype_val
      fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have he : scalarJacobiBilin (hShift 6) u f f =
      1.75 * ‖c‖ ^ 2 - (∫ ξ : 𝕊, gradNormSq (homExt u) ξ * f ξ ^ 2 ∂μ) := by
    have hm : (∫ ξ : 𝕊, f ξ ^ 2 ∂μ) = ‖c‖ ^ 2 / 7 := by
      simp only [f, sq, sphere_inner_moment, real_inner_self_eq_norm_sq]
      norm_num
    have i₁ := (integrable_sphere_of_continuous 6 _ cx).const_mul 12.25
    have i₂ : Integrable (fun ξ : 𝕊 => gradNormSq (homExt u) ξ * f ξ ^ 2) μ :=
      integrable_sphere_of_continuous 6 _ (ce.mul cx)
    have hconst : (1.75 : ℝ) * ‖c‖ ^ 2 = 12.25 * (∫ ξ : 𝕊, f ξ ^ 2 ∂μ) := by
      rw [hm]
      ring
    rw [scalarJacobiBilin_linear hu.contDiffOn (hShift 6) c hf, hconst,
      ← integral_const_mul, ← integral_sub i₁ i₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    norm_num only [f, hShift, Nat.cast_ofNat]
    ring
  have hi (a : ℝ) : Integrable (fun ξ : 𝕊 => y ξ ^ 2 * (‖c‖ ^ 2 + a * f ξ ^ 2)) μ :=
    integrable_sphere_of_continuous 6 _ (cy.mul (continuous_const.add (continuous_const.mul cx)))
  have idy : Integrable (fun ξ : 𝕊 => f ξ ^ 2 * gradNormSq (homExt y) ξ) μ :=
    integrable_sphere_of_continuous 6 _ (cx.mul cd)
  have ht : (∫ ξ : 𝕊, y ξ ^ 2 * (‖c‖ ^ 2 + 17.5 * f ξ ^ 2) ∂μ) -
      3 * (∫ ξ : 𝕊, y ξ ^ 2 * (‖c‖ ^ 2 + 5.25 * f ξ ^ 2) ∂μ) =
      ∫ ξ : 𝕊, (1.75 * f ξ ^ 2 - 2 * ‖c‖ ^ 2) * y ξ ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_sub (hi 17.5) ((hi 5.25).const_mul 3)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  have hs := self_jc_column_form hu hharm b c hb
  have hw := self_jc_column_weight hu hharm b c
  dsimp only at hs hw
  rw [hs, he, hw, integral_sub (hi 5.25) idy, ← ht]
  unfold y f
  ring

end HarmonicMap
