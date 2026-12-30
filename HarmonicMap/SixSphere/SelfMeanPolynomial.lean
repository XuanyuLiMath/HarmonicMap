module

public import HarmonicMap.SixSphere.SelfG17Zonal
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Ring

/-!
# Scalar part of the weak correction

III.2B.1, `main.tex` lines 10830–10860 and 10903–10916. The unweighted
form of the mean profile is diagonal in the constant and the degree-two
components. Its pairing with the axial height is odd.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two scalar integrals for H(𝒴) and 2H(Z,𝒴). -/
theorem self_mean_polynomial (a : 𝔼) (ha : ‖a‖ = 1) (h K : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let q := fun ξ => z ξ ^ 2 - 1 / 7
    let w := fun ξ => h + q ξ * K
    let s := fun ξ => 1 - z ξ ^ 2
    let D := fun ξ => 4 * K ^ 2 * z ξ ^ 2 * s ξ + 6.25 * w ξ ^ 2
    let B := fun ξ => 2 * K * z ξ * s ξ + 6.25 * z ξ * w ξ
    (∫ ξ : 𝕊, D ξ ∂μ) = 6.25 * h ^ 2 + 27 / 49 * K ^ 2 ∧
      (∫ ξ : 𝕊, B ξ ∂μ) = 0 := by
  intro z q w s D B
  refine ⟨?_, sphere_integral_eq_zero_of_odd (f := B) fun x => ?_⟩
  · let A₀ := 6.25 * h ^ 2 + 24 / 49 * K ^ 2
    let A₁ := 12.5 * h * K + 20 / 7 * K ^ 2
    let A₂ := 2.25 * K ^ 2
    have e (ξ : 𝕊) : D ξ = A₀ + A₁ * q ξ + A₂ * (q ξ * q ξ) := by
      unfold D w s q A₀ A₁ A₂
      ring
    have cz : Continuous (fun ξ : 𝕊 => z ξ) := continuous_subtype_val.inner continuous_const
    have cq : Continuous (fun ξ : 𝕊 => q ξ) := (cz.pow 2).sub continuous_const
    have hq : (∫ ξ : 𝕊, q ξ ∂μ) = 0 := by
      have i : Integrable (fun ξ : 𝕊 => z ξ ^ 2) μ :=
        integrable_sphere_of_continuous 6 _ (cz.pow 2)
      unfold q
      rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]
      simp only [z, sq, sphere_inner_moment, real_inner_self_eq_norm_sq, ha]
      norm_num
    have hq' : (∫ ξ : 𝕊, q ξ * q ξ ∂μ) = 4 / 147 := self_zonal_norm a ha
    have i₀ : Integrable (fun _ : 𝕊 => A₀) μ := integrable_const _
    have i₁ : Integrable (fun ξ : 𝕊 => A₁ * q ξ) μ :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul cq)
    have i₂ : Integrable (fun ξ : 𝕊 => A₂ * (q ξ * q ξ)) μ :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cq.mul cq))
    have i : Integrable (fun ξ : 𝕊 => A₀ + A₁ * q ξ) μ := i₀.add i₁
    simp_rw [e]
    rw [integral_add i i₂, integral_add i₀ i₁, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul A₂, hq, hq']
    unfold A₀ A₁ A₂
    ring
  · simp only [B, w, s, q, z, inner_neg_left]
    ring

end HarmonicMap
