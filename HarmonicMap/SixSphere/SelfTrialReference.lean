module

public import HarmonicMap.SixSphere.SelfTrialRadial
import HarmonicMap.SixSphere.SelfRadialReference
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Ring

/-!
# Integral formula for the cylindrical comparison value

III.2A, `main.tex` lines 10649–10665 and 10774–10789. The two mixed
entries use the mean squared height and the first radial moment
weighted by squared height.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The explicit comparison value equals the constant part of the trial form. -/
theorem self_trial_reference (e₇ : 𝔼) (ha : ‖e₇‖ = 1) (a d b₀ : ℝ) :
    let x := fun ξ : 𝕊 => ⟪(ξ : 𝔼), e₇⟫ ^ 2
    let s := fun ξ => 1 - x ξ
    let r := fun ξ => Real.sqrt (s ξ)
    let k := fun ξ => 1 + b₀ * x ξ
    let J := fun ξ => s ξ * (5.25 * k ξ ^ 2 - 4 * b₀ * x ξ * k ξ + 4 * b₀ ^ 2 * x ξ * s ξ)
    let R := 75 * Real.pi / 256
    let dk := fun ξ => 6 - 2 * b₀ + 24 * b₀ * x ξ
    let H := 12.5 * d ^ 2 - d * R * (27 * (1 + a) + 11 * b₀ / 8) + 13 -
      2 * b₀ / 7 + 25 * b₀ ^ 2 / 21 + 22.5 * a * (1 + b₀ / 7) + 225 / 16 * a ^ 2 +
      0.10 * (1 / 2 - 11 * b₀ / 21 + 5 * b₀ ^ 2 / 42)
    H = (∫ ξ, 6 * J ξ - 14 * k ξ ^ 2 ∂μ) + 0.10 * (∫ ξ, J ξ - 4 * k ξ ^ 2 ∂μ) +
      22.5 * a * (∫ ξ, k ξ ∂μ) + (12.5 * d ^ 2 + 225 / 16 * a ^ 2) -
      2 * d * ((∫ ξ, (37.5 * k ξ - 4 * dk ξ) * r ξ ∂μ) + a * (13.5 * ∫ ξ, r ξ ∂μ)) := by
  intro x s r k J R dk H
  have cx : Continuous x := (continuous_subtype_val.inner continuous_const).pow 2
  have cr : Continuous r := (continuous_const.sub cx).sqrt
  have ix : Integrable x μ := integrable_sphere_of_continuous 6 _ cx
  have ir : Integrable r μ := integrable_sphere_of_continuous 6 _ cr
  have irx : Integrable (fun ξ => r ξ * x ξ) μ := integrable_sphere_of_continuous 6 _ (cr.mul cx)
  have hx : (∫ ξ, x ξ ∂μ) = 1 / 7 := by
    have h := sphere_inner_moment 6 e₇ e₇
    rw [real_inner_self_eq_norm_sq, ha] at h
    norm_num [x, pow_two] at h ⊢
    exact h
  have hk : (∫ ξ, k ξ ∂μ) = 1 + b₀ / 7 := by
    unfold k
    rw [integral_add (integrable_const _) (ix.const_mul _), integral_const_mul, hx,
      integral_const, probReal_univ, one_smul]
    ring
  have hr : (∫ ξ, r ξ ∂μ) = R := self_radial_reference e₇ ha
  obtain ⟨hrx, -, hJ, hJ'⟩ := self_trial_radial_polynomial e₇ ha b₀
  have hm : (∫ ξ, (37.5 * k ξ - 4 * dk ξ) * r ξ ∂μ) =
      (13.5 + 11 * b₀ / 16) * R := by
    have h (ξ : 𝕊) : (37.5 * k ξ - 4 * dk ξ) * r ξ =
        (13.5 + 8 * b₀) * r ξ - 58.5 * b₀ * (r ξ * x ξ) := by
      unfold k dk
      ring
    simp_rw [h]
    have hrx' : (∫ ξ, r ξ * x ξ ∂μ) = R / 8 := hrx
    rw [integral_sub (ir.const_mul _) (irx.const_mul _), integral_const_mul,
      integral_const_mul, hr, hrx']
    ring
  have h₁ : (∫ ξ, 6 * J ξ - 14 * k ξ ^ 2 ∂μ) =
      13 - 2 * b₀ / 7 + 25 * b₀ ^ 2 / 21 := hJ
  have h₂ : (∫ ξ, J ξ - 4 * k ξ ^ 2 ∂μ) =
      1 / 2 - 11 * b₀ / 21 + 5 * b₀ ^ 2 / 42 := hJ'
  rw [h₁, h₂, hk, hm, hr]
  unfold H
  ring

end HarmonicMap
