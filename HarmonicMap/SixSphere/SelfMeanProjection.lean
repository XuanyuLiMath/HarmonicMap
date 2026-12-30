module

public import HarmonicMap.Link.ArrayLinear
import HarmonicMap.Calculus.Laplacian
import HarmonicMap.Calculus.LinearHomExt
import Mathlib.Tactic.Module

/-!
# Pairing the projection array with the weak mean correction

III.2B.1, `main.tex` lines 10840–10861 and 10903–10916. Green's identity
transfers the energy density onto the height profile. Only its centered
quadratic term survives, with eigenvalue fourteen.
-/

open Metric MeasureTheory
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The vector-valued weak mean profile has only its degree-two part in the Laplacian. -/
theorem self_mean_projection_laplacian (a b : 𝔼) (ha : ‖a‖ = 1) (h K : ℝ)
    {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x : 𝔼 => (⟪x, a⟫ : ℝ)
    let q := fun x => z x ^ 2 - 1 / 7
    let w := fun x => h + q x * K
    Δ (homExt fun x => w x • b) ξ = (-14 * K * q ξ) • b := by
  intro z q w
  let Z := homExt z
  have he : (fun x : 𝔼 => innerSL ℝ a x) = z := by
    funext x
    rw [innerSL_apply_apply, real_inner_comm]
  have hξ₀ := ne_of_mem_sphere hξ one_ne_zero
  have ho : ({0}ᶜ : Set 𝔼) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ₀
  have cZ : ContDiffAt ℝ 2 Z ξ := by
    unfold Z
    rw [← he]
    exact ((contDiffOn_homExt_clm (d := 6) (innerSL ℝ a)).contDiffAt ho).of_le (by norm_cast)
  have hZ : Z ξ = z ξ := by simp [Z, homExt, mem_sphere_zero_iff_norm.mp hξ]
  have ΔZ : Δ Z ξ = -6 * z ξ := by
    have hp := laplacian_homExt_linear (innerSL ℝ a) ξ hξ
    rw [he, innerSL_apply_apply, real_inner_comm ξ a] at hp
    norm_num [Z, z, smul_eq_mul] at hp ⊢
    exact hp
  have grad : gradient Z ξ = a - z ξ • ξ := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient_left, inner_sub_left, real_inner_smul_left]
    have hx := conformalField_clm (d := 6) (innerSL ℝ a) v hξ
    rw [conformalField, he, innerSL_apply_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_comm ξ a, mul_comm] at hx
    exact hx
  have dZ : fderiv ℝ Z ξ (gradient Z ξ) = 1 - z ξ ^ 2 := by
    rw [grad, map_sub, map_smul, show fderiv ℝ Z ξ ξ = 0 from
      fderiv_homExt_apply_self_eq_zero
        (contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn) hξ₀,
      smul_zero, sub_zero, ← inner_gradient_left, grad, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ha, one_pow, pow_two]
  let W := fun x => Z x • Z x
  have cW : ContDiffAt ℝ 2 W ξ := cZ.smul cZ
  have dW : Δ W ξ = -14 * q ξ := by
    unfold W q
    rw [laplacian_fun_smul cZ cZ, dZ, ΔZ, hZ]
    simp only [smul_eq_mul]
    ring
  let C := fun _ : 𝔼 => (h - K / 7) • b
  let D := (ContinuousLinearMap.id ℝ ℝ).smulRight (K • b)
  have hw : (homExt fun x => w x • b) = C + D ∘ W := by
    funext x
    simp only [homExt, w, q, C, Pi.add_apply, Function.comp_apply, D,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, W, Z, smul_eq_mul]
    module
  have cC : ContDiffAt ℝ 2 C ξ := contDiffAt_const
  have cD : ContDiffAt ℝ 2 (D ∘ W) ξ := D.contDiff.contDiffAt.comp ξ cW
  rw [hw, cC.laplacian_add cD, cW.laplacian_CLM_comp_left, Function.comp_apply, dW]
  simp only [C, InnerProductSpace.laplacian_const, Pi.zero_apply, zero_add, D,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  module

/-- The constant and centered quadratic contributions to the weak mean pairing in (AE). -/
theorem self_mean_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b : 𝔼) (ha : ‖a‖ = 1) (h K : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let q := fun ξ => z ξ ^ 2 - 1 / 7
    let w := fun ξ => h + q ξ * K
    reducedBilin (d := 6) 6 (hShift 6) u u 0 (fun ξ => w ξ • b) 0 =
      37.5 * (∫ ξ : 𝕊, y ξ ∂μ) * h - (18.5 / 14) * (14 * ∫ ξ : 𝕊, q ξ * y ξ ∂μ) * K := by
  intro z y q w
  let g := fun x => w x • b
  have hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have hq : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ := (hz.pow 2).sub contDiffOn_const
  have hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ := contDiffOn_const.add (hq.mul contDiffOn_const)
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := hw.smul contDiffOn_const
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have cy := continuous_sphere_restrict hy.continuousOn
  have iy := integrable_sphere_of_continuous 6 _ cy
  have iqy : Integrable (fun ξ : 𝕊 => q ξ * y ξ) μ :=
    integrable_sphere_of_continuous 6 _ ((continuous_sphere_restrict hq.continuousOn).mul cy)
  have iug := integrable_inner_field hu.contDiffOn hg
  have ie : Integrable (fun ξ : 𝕊 => gradNormSq (homExt u) ξ * ⟪u ξ, g ξ⟫) μ :=
    ((integrable_gradInner_add_mul (continuousOn_gradNormSq hu.contDiffOn) hu.contDiffOn hg).sub
      (integrable_gradInner_add_mul (c := fun _ => 0) continuousOn_const hu.contDiffOn hg)).congr
        (Filter.Eventually.of_forall fun ξ => by simp)
  have he : (∫ ξ : 𝕊, gradNormSq (homExt u) ξ * ⟪u ξ, g ξ⟫ ∂μ) =
      (14 * K) * (∫ ξ : 𝕊, q ξ * y ξ ∂μ) := by
    rw [← integral_gradInner_link hu hharm hg]
    simp_rw [gradInner_comm (homExt u) (homExt g)]
    rw [sphere_green_identity 6 g u hg hu.contDiffOn, ← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hΔ : Δ (homExt g) (ξ : 𝔼) = (-14 * K * q ξ) • b :=
      self_mean_projection_laplacian a b ha h K ξ.2
    simp only [hΔ, real_inner_smul_left, real_inner_comm b (u ξ), y]
    ring
  have hp : (∫ ξ : 𝕊, ⟪u ξ, g ξ⟫ ∂μ) =
      h * (∫ ξ : 𝕊, y ξ ∂μ) + K * (∫ ξ : 𝕊, q ξ * y ξ ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iy.const_mul h)
      (iqy.const_mul K)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [g, w, y, real_inner_smul_right]
    ring
  refine (reducedBilin_self hu hharm 6 (hShift 6) hg 0
    (EuclideanSpace.basisFun (Fin 7) ℝ)).trans ?_
  simp only [zero_apply, inner_zero_right, Finset.sum_const_zero, mul_zero, add_zero]
  have hi (ξ : 𝕊) : (6 * hShift 6 - (6 - 2) * gradNormSq (homExt u) ξ) * ⟪u ξ, g ξ⟫ =
      37.5 * ⟪u ξ, g ξ⟫ - 4 * (gradNormSq (homExt u) ξ * ⟪u ξ, g ξ⟫) := by
    norm_num only [hShift, Nat.cast_ofNat]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hi),
    integral_sub (iug.const_mul _) (ie.const_mul _), integral_const_mul, integral_const_mul,
    he, hp]
  ring

end HarmonicMap
