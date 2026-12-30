module

public import HarmonicMap.Link.ArrayLinear
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Ring

/-!
# The height rotation

III.2A.4, `main.tex` lines 10791–10803. The linear map defining Z has
rank one, so its current vanishes pointwise. The remaining entries in
its trace are the weak mass and its height-weighted analogue.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The complete trace H(Z) of the weak height rotation. -/
theorem self_trial_height {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b : 𝔼)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let Z := fun ξ => z ξ • b
    reducedTrace (d := 6) 6 (hShift 6) u Z 0 =
      1.75 + ∫ ξ : 𝕊, (5 + 26.25 * z ξ ^ 2) * y ξ ^ 2 ∂μ := by
  intro z y Z
  let L := (innerSL ℝ a).smulRight b
  let e := EuclideanSpace.basisFun (Fin 7) ℝ
  have hL (ξ : 𝔼) : L ξ = z ξ • b := by
    unfold L z
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm ξ a]
  have hZ : Z = fun ξ => L ξ := funext fun ξ => (hL ξ).symm
  have hN (ξ : 𝔼) : ‖L ξ‖ ^ 2 = z ξ ^ 2 := by
    rw [hL, norm_smul, hb, mul_one, Real.norm_eq_abs, sq_abs]
  have hS : ∑ i, ‖L (e i)‖ ^ 2 = 1 := by
    simp only [hN, z, e.sum_sq_inner_right, ha, one_pow]
  have hA (ξ : 𝔼) : ‖L.adjoint (u ξ)‖ ^ 2 = y ξ ^ 2 := by
    have he : L.adjoint (u ξ) = y ξ • a := by
      refine ext_inner_left ℝ fun w => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, hL, real_inner_smul_left,
        real_inner_smul_right, real_inner_comm (u ξ) b, mul_comm]
    rw [he, norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs]
  have hj (ξ : 𝕊) : currentPairing (d := 6) u (fun x => L x) L ξ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [hL, real_inner_smul_right]
    ring
  have hq (ξ : 𝕊) : ⟪u ξ, L ξ⟫ ^ 2 = z ξ ^ 2 * y ξ ^ 2 := by
    rw [hL, real_inner_smul_right, mul_pow]
  have cz : Continuous (fun ξ : 𝕊 => z ξ) := continuous_subtype_val.inner continuous_const
  have cy : Continuous (fun ξ : 𝕊 => y ξ) :=
    (continuous_sphere_restrict hu.contDiffOn.continuousOn).inner continuous_const
  have iz : Integrable (fun ξ : 𝕊 => z ξ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (cz.pow 2)
  have iy : Integrable (fun ξ : 𝕊 => y ξ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (cy.pow 2)
  have iq : Integrable (fun ξ : 𝕊 => z ξ ^ 2 * y ξ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ ((cz.pow 2).mul (cy.pow 2))
  have hz : (∫ ξ : 𝕊, z ξ ^ 2 ∂μ) = 1 / 7 := by
    simp only [z, sq, sphere_inner_moment, real_inner_self_eq_norm_sq, ha]
    norm_num
  have hi (ξ : 𝕊) : (5 + 26.25 * z ξ ^ 2) * y ξ ^ 2 =
      5 * y ξ ^ 2 + 26.25 * (z ξ ^ 2 * y ξ ^ 2) := by ring
  rw [hZ, reducedTrace_clm hu hharm 6 (hShift 6) L e, hS]
  simp only [hA, hj, integral_zero, hN, hq, hi]
  rw [integral_sub iz iq, integral_add (iy.const_mul 5) (iq.const_mul 26.25),
    integral_const_mul, integral_const_mul, hz]
  norm_num only [hShift, Nat.cast_ofNat]
  ring

end HarmonicMap
