module

public import HarmonicMap.SixSphere.SelfMomentNineAction
import HarmonicMap.SixSphere.TestSlopes
import HarmonicMap.Sphere.SphereMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairing with the weak first harmonic

III.3E.5, `main.tex` lines 13423–13434. Transfer the multiplier
to the linear harmonic on the last axis. Its direction is orthogonal
to that axis, so the mixed fourth moment has coefficient 1/63.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem moment_nine_linear_mass (a w : 𝔼) (ha : ‖a‖ = 1) (hw : ⟪w, a⟫ = 0)
    {φ : 𝓛} {α : ℝ} (hv : ⇑φ =ᵐ[μ] fun ξ => α * ⟪(ξ : 𝔼), a⟫) :
    ‖sphereMul 6 w φ‖ ^ 2 = α ^ 2 * ‖w‖ ^ 2 / 63 := by
  have he : ⇑(sphereMul 6 w φ) =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), w⟫ * (α * ⟪(ξ : 𝔼), a⟫) := by
    filter_upwards [coeFn_sphereMul 6 w φ, hv] with ξ h h'
    rw [h, h']
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
  calc
    _ = α ^ 2 * (∫ ξ, ⟪(ξ : 𝔼), a⟫ ^ 2 * ⟪(ξ : 𝔼), w⟫ ^ 2 ∂μ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      ring
    _ = _ := by rw [integral_inner_sq_mul_inner_sq, ha, hw]; ring

/-- The weak linear term of (M.1) costs at most 0.648 times the weak amplitude per unit norm. -/
theorem self_moment_nine_linear (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (t d : Fin 6 → ℝ)
    {H V : Fin 7 → 𝓛} (hH : ∀ r : Fin 6, H r.castSucc = 0)
    {α : ℝ} (hv : ⇑(V (Fin.last 6)) =ᵐ[μ] fun ξ => α * ⟪(ξ : 𝔼), e (Fin.last 6)⟫)
    (ht : Real.sqrt (∑ i, t i ^ 2) ≤ 0.642) :
    |selfMomentPair e 8 0 t d H V| ≤ 0.648 * Real.sqrt (α ^ 2) * ‖H (Fin.last 6)‖ := by
  let w := selfMomentLift e (fun i => 8 * t i)
  have hp : selfMomentPair e 8 0 t d H V =
      ⟪sphereMul 6 w (H (Fin.last 6)), V (Fin.last 6)⟫ := by
    simp only [selfMomentPair, Fin.sum_univ_castSucc (n := 6), hH, map_zero, inner_zero_left,
      sub_self, mul_zero, zero_mul, sum_const_zero, zero_add, add_zero, w, self_moment_lift_mul,
      sum_inner, real_inner_smul_left]
  have ho : ⟪w, e (Fin.last 6)⟫ = 0 := by
    simp only [w, selfMomentLift, sum_inner, real_inner_smul_left, e.inner_eq_ite,
      Fin.castSucc_ne_last, ite_false, mul_zero, sum_const_zero]
  have hw : ‖w‖ ^ 2 ≤ 8 ^ 2 * (0.642 : ℝ) ^ 2 := by
    have ht₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at ht₂
    simp only [w, self_moment_lift_norm, mul_pow, ← mul_sum]
    exact mul_le_mul_of_nonneg_left ht₂ (sq_nonneg _)
  rw [hp, sphereMul_symm, real_inner_comm]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [moment_nine_linear_mass _ w (e.norm_eq_one _) ho hv, mul_pow, Real.sq_sqrt (sq_nonneg α)]
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg α), sq_nonneg α]

end HarmonicMap
