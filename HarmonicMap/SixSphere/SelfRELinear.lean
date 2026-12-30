module

public import HarmonicMap.SixSphere.SelfCubicMass
import HarmonicMap.Sphere.QuadraticPart
import HarmonicMap.Sphere.QuadraticMoment

/-!
# The linear component of a diagonal quadratic times a coordinate

III.3A.3, `main.tex` lines 12013–12053. The fourth moment gives
the coefficient of the linear projection on the round six-sphere,
without a trace condition on the diagonal multiplier.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem re_linear_moment (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (i j : Fin 7) {φ ψ : 𝓛} (a : 𝔼)
    (hφ : ⇑φ =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫)
    (hψ : ⇑ψ =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), a⟫) :
    ⟪sphereMul 6 (e j) φ, sphereMul 6 (e j) ψ⟫ =
      (⟪e i, a⟫ + (if j = i then 2 * ⟪e i, a⟫ else 0)) / 63 := by
  have hv : ⇑(sphereMul 6 (e j) φ) =ᵐ[μ]
      fun ξ => ⟪(ξ : 𝔼), e j⟫ * ⟪(ξ : 𝔼), e i⟫ := by
    filter_upwards [coeFn_sphereMul 6 (e j) φ, hφ] with ξ h h'
    rw [h, h']
  have hw : ⇑(sphereMul 6 (e j) ψ) =ᵐ[μ]
      fun ξ => ⟪(ξ : 𝔼), e j⟫ * ⟪(ξ : 𝔼), a⟫ := by
    filter_upwards [coeFn_sphereMul 6 (e j) ψ, hψ] with ξ h h'
    rw [h, h']
  rw [inner_eq_integral_of_aeeq _ _ hv hw]
  have h := sphere_fourth_moment (d := 6) (e j) (e i) (e j) a
  rw [e.inner_eq_one] at h
  push_cast at h
  by_cases hji : j = i
  · subst j
    rw [ite_eq_left rfl]
    rw [e.inner_eq_one] at h
    linarith only [h]
  · rw [ite_eq_right hji]
    rw [e.inner_eq_ite, e.inner_eq_ite, ite_eq_right hji, ite_eq_right (Ne.symm hji)] at h
    linarith only [h]

/-- The degree-one projection of a quadratic multiplier on a coordinate. -/
theorem self_re_linear (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : Fin 7)
    {φ : 𝓛} (hm : φ ∈ sphericalHarmonic 6 1)
    (hφ : ⇑φ =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫) (w : Fin 7 → ℝ) :
    (sphericalHarmonic 6 1).starProjection
      (quadraticOp (fun j => sphereMul 6 (e j)) w φ) =
      (((∑ j, w j) + 2 * w i) / 9) • φ := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.smul_mem _ _ hm) ?_
  intro ψ hψ
  obtain ⟨P, hP, -, hPae⟩ := exists_harmonicPoly_of_mem hψ
  obtain ⟨a, ha⟩ := evalPoly_homogeneous_one_linear 6 P hP
  have hae : ⇑ψ =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), a⟫ := by
    filter_upwards [hPae] with ξ h
    rw [h, ha]
  have hL := fun j => sphere_harmonicLadder (d := 6) (e.norm_eq_one j)
  rw [inner_sub_left, inner_quadraticOp hL, real_inner_smul_left,
    inner_eq_integral_of_aeeq _ _ hφ hae, sphere_inner_moment]
  simp_rw [fun j => re_linear_moment e i j a hφ hae, ← mul_div_assoc,
    mul_add, mul_ite, mul_zero]
  rw [← sum_div, sum_add_distrib, ← sum_mul, sum_ite_eq' _ i, ite_eq_left (mem_univ _)]
  push_cast
  ring

end HarmonicMap
