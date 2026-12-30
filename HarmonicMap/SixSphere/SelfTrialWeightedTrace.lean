module

public import HarmonicMap.Defs.SixSphereArray
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Link.HomExtHessian
import Mathlib.Tactic.Ring

/-!
# Weighted trace for the cylindrical trial field

III.2A.4, `main.tex` lines 10737–10753. Apply the trace identity to
`k • u`. The derivative of the weight cancels in the alternating current
and contributes a single axial term in the trace.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem trial_weighted_point {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (T : 𝔼 →L[ℝ] 𝔼) {k : 𝔼 → ℝ} (hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ)
    {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let U := fun x => k x • u x
    let D := fun f : 𝔼 → 𝔼 => ∑ i, ⟪conformalField f (EuclideanSpace.single i 1) ξ,
      T (EuclideanSpace.single i 1)⟫
    D U = k ξ * D u + fderiv ℝ (homExt k) ξ (T.adjoint (u ξ)) ∧
    currentPairing U (fun x => T x) T ξ = k ξ ^ 2 * currentPairing u (fun x => T x) T ξ := by
  intro U D
  have du (v : 𝔼) : conformalField U v ξ =
      fderiv ℝ (homExt k) ξ v • u ξ + k ξ • conformalField u v ξ := by
    unfold U conformalField
    rw [fderiv_homExt_smul_field hk hu.contDiffOn (ne_of_mem_sphere hξ one_ne_zero),
      homExt_apply_sphere _ hξ, homExt_apply_sphere _ hξ]
  constructor
  · have he : T.adjoint (u ξ) =
        ∑ i, ⟪u ξ, T (EuclideanSpace.single i 1)⟫ • EuclideanSpace.single i 1 := by
      rw [← (EuclideanSpace.basisFun (Fin (6 + 1)) ℝ).sum_repr' (T.adjoint (u ξ))]
      refine sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.basisFun_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    unfold D
    rw [he, map_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [du, inner_add_left, real_inner_smul_left, real_inner_smul_left, map_smul, smul_eq_mul]
    ring
  · rw [currentPairing, currentPairing, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [du]
    simp only [U, inner_add_left, real_inner_smul_left]
    ring

private theorem trial_weight_derivative (a w : 𝔼) (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0)
    (b₀ : ℝ) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let k := fun x => 1 + b₀ * z x ^ 2
    fderiv ℝ (homExt k) ξ (T.adjoint w) = -2 * b₀ * z ξ ^ 2 * ⟪w, T ξ⟫ := by
  intro z k
  have hz : z = fun x => innerSL ℝ a x := by
    funext x
    exact real_inner_comm a x
  have hzC : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ := by
    rw [hz]
    exact contDiffOn_homExt_clm (innerSL ℝ a)
  have dz : fderiv ℝ (homExt z) ξ (T.adjoint w) = -(z ξ * ⟪w, T ξ⟫) := by
    change conformalField z (T.adjoint w) ξ = _
    rw [hz, conformalField_clm _ _ hξ, smul_eq_mul, innerSL_apply_apply,
      innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right, hT, inner_zero_left,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm w]
    simp only [innerSL_apply_apply]
    ring
  have h := hasFDerivAt_homExt_sphere hzC hξ
  have dk := (hasFDerivAt_const (1 : ℝ) ξ).add ((hasFDerivAt_const b₀ ξ).mul (h.mul h))
  rw [show homExt k = fun x => 1 + b₀ * (homExt z x * homExt z x) by
    funext x; simp only [homExt, k, pow_two]]
  refine (congrArg (fun A => A (T.adjoint w)) dk.fderiv).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, homExt_apply_sphere _ hξ, dz]
  ring

/-- The scalar trace term of the weighted linear trial, in terms of the current. -/
theorem self_trial_weighted_trace {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a : 𝔼) (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (b₀ : ℝ) :
    let z := fun ξ => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let D := fun ξ => ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
      T (EuclideanSpace.single i 1)⟫
    let R := currentPairing (d := 6) u (fun x => T x) T
    2 * (∫ ξ, k ξ ^ 2 * τ ξ * D ξ ∂μ) =
      ∫ ξ, k ξ ^ 2 * R ξ + (7 * k ξ ^ 2 + 4 * b₀ * z ξ ^ 2 * k ξ) * τ ξ ^ 2 -
        k ξ ^ 2 * ‖T.adjoint (u ξ)‖ ^ 2 ∂μ := by
  intro z k τ D R
  let U := fun ξ => k ξ • u ξ
  let Q := fun ξ : 𝕊 => ⟪U ξ, T ξ⟫ * (∑ i, ⟪conformalField U (EuclideanSpace.single i 1) ξ,
    T (EuclideanSpace.single i 1)⟫)
  let J := fun ξ : 𝕊 => 2 * b₀ * z ξ ^ 2 * k ξ * τ ξ ^ 2
  let C := fun ξ : 𝕊 => currentPairing U (fun x => T x) T ξ
  let Y := fun ξ : 𝕊 => ⟪U ξ, T ξ⟫ ^ 2
  let B := fun ξ : 𝕊 => ‖T.adjoint (U ξ)‖ ^ 2
  have hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ :=
    contDiffOn_const.add (contDiffOn_const.mul (hz.pow 2))
  have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ := hk.smul hu.contDiffOn
  have hL (ξ : 𝕊) : k ξ ^ 2 * τ ξ * D ξ = Q ξ + J ξ := by
    have hd := (trial_weighted_point hu T hk ξ.2).1
    rw [trial_weight_derivative a (u ξ) T hT b₀ ξ.2] at hd
    change (∑ i, ⟪conformalField U (EuclideanSpace.single i 1) ξ, T (EuclideanSpace.single i 1)⟫)
      = k ξ * D ξ + -2 * b₀ * z ξ ^ 2 * τ ξ at hd
    unfold Q
    rw [hd]
    simp only [U, real_inner_smul_left, τ, J]
    ring
  have hR (ξ : 𝕊) : k ξ ^ 2 * R ξ + (7 * k ξ ^ 2 + 4 * b₀ * z ξ ^ 2 * k ξ) * τ ξ ^ 2 -
      k ξ ^ 2 * ‖T.adjoint (u ξ)‖ ^ 2 = (C ξ + 7 * Y ξ - B ξ) + 2 * J ξ := by
    unfold C
    rw [(trial_weighted_point hu T hk ξ.2).2]
    simp only [R, Y, B, J, U, τ, real_inner_smul_left, map_smul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cU := continuous_sphere_restrict hU.continuousOn
  have cT := continuous_sphere_restrict (contDiffOn_homExt_clm (d := 6) T).continuousOn
  have iQ : Integrable Q μ := integrable_sphere_of_continuous 6 _ ((cU.inner cT).mul
    (continuous_finsetSum _ fun i _ =>
      (continuous_sphere_restrict (contDiffOn_homExt_conformalField hU
        (EuclideanSpace.single i 1)).continuousOn).inner continuous_const))
  have iJ : Integrable J μ := integrable_sphere_of_continuous 6 _
    (((continuous_const.mul ((continuous_sphere_restrict hz.continuousOn).pow 2)).mul
      (continuous_sphere_restrict hk.continuousOn)).mul ((cu.inner cT).pow 2))
  have iC : Integrable C μ := integrable_currentPairing hU (contDiffOn_homExt_clm T) T
  have iY : Integrable Y μ := integrable_sphere_of_continuous 6 _ ((cU.inner cT).pow 2)
  have iB : Integrable B μ := integrable_sphere_of_continuous 6 _
    ((T.adjoint.continuous.comp cU).norm.pow 2)
  have iCY : Integrable (fun ξ => C ξ + 7 * Y ξ) μ := iC.add (iY.const_mul 7)
  have h : 2 * (∫ ξ, Q ξ ∂μ) = (∫ ξ, C ξ ∂μ) + 7 * (∫ ξ, Y ξ ∂μ) - ∫ ξ, B ξ ∂μ := by
    simpa only [show ((6 : ℕ) : ℝ) + 1 = 7 by norm_num] using two_mul_integral_inner_mul_trace hU T
  rw [integral_congr_ae (Filter.Eventually.of_forall hL),
    integral_congr_ae (Filter.Eventually.of_forall hR),
    integral_add iQ iJ, integral_add (iCY.sub' iB) (iJ.const_mul 2), integral_sub iCY iB,
    integral_add iC (iY.const_mul 7), integral_const_mul 7, integral_const_mul 2, mul_add, h]

end HarmonicMap
