module

public import HarmonicMap.SixSphere.SelfJCColumnWeight
import HarmonicMap.SixSphere.AngularLength
import HarmonicMap.Sphere.Ladder
import Mathlib.Tactic.Ring

/-!
# Decomposing the cost of the strong projection column

III.2B.2, `main.tex` lines 11023–11033. Write the column as
`f b - y (f u)`. Adding the scalar mixed term to the energy of
`y (f u)` cancels the two contributions from the link energy.
-/

open Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem jc_column_expand {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (h : ℝ) (b : 𝔼) (hb : ‖b‖ = 1) {f : 𝔼 → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) :
    let y := fun x => (⟪u x, b⟫ : ℝ)
    let U := fun x => f x • u x
    shiftedJacobiForm h u (arrayColumn (d := 6) u U 0 b) =
      scalarJacobiBilin h u f f + shiftedJacobiForm h u (fun x => y x • U x) -
        2 * scalarJacobiBilin h u f (fun x => y x ^ 2 * f x) := by
  intro y U
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ := hf.smul hu.contDiffOn
  have hV : ContDiffOn ℝ ∞ (homExt fun x => y x • U x) {0}ᶜ := hy.smul hU
  have hW : ContDiffOn ℝ ∞ (homExt fun x => f x • b) {0}ᶜ := hf.smul contDiffOn_const
  have hp (x : 𝔼) (hx : x ∈ sphere 0 1) : arrayColumn (d := 6) u U 0 b x =
      f x • b + (-1 : ℝ) • (y x • U x) := by
    simp only [arrayColumn, y, U, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere x hx), one_pow, mul_one,
      conformalField, map_zero, zero_apply, add_zero, neg_one_smul, sub_eq_add_neg]
  have he : shiftedJacobiForm h u (arrayColumn (d := 6) u U 0 b) =
      shiftedJacobiForm h u (fun x => f x • b + (-1 : ℝ) • (y x • U x)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [gradNormSq_homExt_congr (g := fun x => f x • b + (-1 : ℝ) • (y x • U x)) hp ξ.2,
      hp ξ ξ.2]
  have ht : (fun x => (⟪y x • U x, b⟫ : ℝ)) = fun x => y x ^ 2 * f x := by
    funext x
    simp only [U, y, real_inner_smul_left]
    ring
  rw [he, shiftedJacobiForm_add_smul h (-1) hu.contDiffOn hV hW,
    shiftedJacobiForm_smul_const (d := 6) h hb hf, ← scalarJacobiBilin_self,
    shiftedJacobiBilin_smul_const h b hV hf, ht,
    scalarJacobiBilin_comm h (fun x => y x ^ 2 * f x) f]
  ring

/-- Reduce the projection cost to two scalar entries and a fourth moment. -/
theorem self_jc_column_form {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b c : 𝔼) (hb : ‖b‖ = 1) :
    let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let U := fun ξ => f ξ • u ξ
    shiftedJacobiForm (hShift 6) u (arrayColumn (d := 6) u U 0 b) =
      scalarJacobiBilin (hShift 6) u f f +
        (∫ ξ : 𝕊, y ξ ^ 2 * (‖c‖ ^ 2 + 17.5 * f ξ ^ 2) ∂μ) -
        3 * scalarJacobiBilin (hShift 6) u f (fun x => y x ^ 2 * f x) := by
  intro f y U
  have hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ := contDiffOn_homExt_inner_left c
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ := hf.smul hu.contDiffOn
  let ψ := fun x => y x ^ 2 * f x
  have hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ := (hy.pow 2).mul hf
  have cg {g : 𝔼 → 𝔼} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
      Continuous fun ξ : 𝕊 => gradNormSq (homExt g) ξ :=
    (continuousOn_gradNormSq hg).comp_continuous continuous_subtype_val
      fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have cy := continuous_sphere_restrict hy.continuousOn
  have cf := continuous_sphere_restrict hf.continuousOn
  have cU := continuous_sphere_restrict hU.continuousOn
  have i₁ : Integrable (fun ξ : 𝕊 => y ξ ^ 2 *
      (gradNormSq (homExt U) ξ + hShift 6 * ‖U ξ‖ ^ 2)) μ :=
    integrable_sphere_of_continuous 6 _
      ((cy.pow 2).mul ((cg hU).add (continuous_const.mul (cU.norm.pow 2))))
  have i₂ : Integrable (fun ξ : 𝕊 => ψ ξ *
      (((6 : ℕ) + hShift 6 - gradNormSq (homExt u) ξ) * f ξ)) μ :=
    integrable_sphere_of_continuous 6 _ ((continuous_sphere_restrict hψ.continuousOn).mul
      ((continuous_const.sub (cg hu.contDiffOn)).mul cf))
  have he : shiftedJacobiForm (hShift 6) u (fun x => y x • U x) +
      scalarJacobiBilin (hShift 6) u f ψ =
        ∫ ξ : 𝕊, y ξ ^ 2 * (‖c‖ ^ 2 + 17.5 * f ξ ^ 2) ∂μ := by
    rw [shiftedJacobiForm_height_smul hu hharm (hShift 6) b hU,
      scalarJacobiBilin_linear hu.contDiffOn (hShift 6) c hψ, ← integral_add i₁ i₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hgrad : gradNormSq (homExt f) ξ = ‖c‖ ^ 2 - f ξ ^ 2 := self_jc_column_gradient c ξ
    simp only [U, ψ, gradNormSq_homExt_smul_unit hf hu ξ.2, hgrad, norm_smul, Real.norm_eq_abs,
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), mul_one, sq_abs]
    norm_num only [hShift, Nat.cast_ofNat]
    ring
  rw [jc_column_expand hu (hShift 6) b hb hf, ← he]
  unfold ψ y
  ring

end HarmonicMap
