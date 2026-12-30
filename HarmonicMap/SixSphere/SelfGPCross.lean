module

public import HarmonicMap.SixSphere.SelfGPCharge
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorbing the product of the two radial remainders

III.4A.5, `main.tex` lines 13996–14040, (WH19). Use the positive
odd coefficient as a square weight, keeping the trace cost separate.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gp_product {K A D : ℝ} (hK : 0 < K) (h : A ^ 2 ≤ D * K) (y z : ℝ) :
    -(2 * A) * (y * z) ≤ D * y ^ 2 + K * z ^ 2 := by
  apply le_of_mul_le_mul_left _ hK
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg y), sq_nonneg (A * y + K * z)]

private theorem gp_cross_point {p E α : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : 4.46 + 1.15 * p + 1.14 * p ^ 2 ≤ E)
    (he' : 1.9 * (4.46 + 1.15 * p + 1.14 * p ^ 2) + 2.625 ≤ 1.9 * E + 26.25 * α ^ 2)
    (t : ℝ) (ht : 0 < 1 - t ^ 2) (y z : ℝ) :
    -(2 * α) * (Real.sqrt (1 - t ^ 2) * t * selfWRU (t ^ 2) * y * z) ≤
      (37 - 10 * p) * α ^ 2 * y ^ 2 + ((1.9 * E + 26.25 * α ^ 2) * z ^ 2 -
        (1.4 * E + 26.25 * α ^ 2) * (t * z) ^ 2) := by
  let K := E / 2 * t ^ 2 + (1.9 * E + 26.25 * α ^ 2) * (1 - t ^ 2)
  have hE : 0 < E := by linarith only [he, hp, sq_nonneg p]
  have hK : 0 < K := by unfold K; positivity
  have h : (α * Real.sqrt (1 - t ^ 2) * t * selfWRU (t ^ 2)) ^ 2 ≤
      (37 - 10 * p) * α ^ 2 * K := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le]
    exact self_gp_charge hp hp' (sq_nonneg α) he he' _ (sq_nonneg t) (by linarith)
  have hc := gp_product hK h y z
  unfold K at hc
  linarith only [hc]

/-- Integrated (WH19), in the mass and height-weighted mass of the odd remainder. -/
theorem self_gp_cross (a : 𝔼) (ha : ‖a‖ = 1) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (hh : ContinuousOn h (Icc (-1) 1))
    {p E α : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (he : 4.46 + 1.15 * p + 1.14 * p ^ 2 ≤ E)
    (he' : 1.9 * (4.46 + 1.15 * p + 1.14 * p ^ 2) + 2.625 ≤ 1.9 * E + 26.25 * α ^ 2) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (-(2 * α)) * (∫ t, r t * t * selfWRU (t ^ 2) * h t * g t ∂ν) ≤
      (37 - 10 * p) * α ^ 2 * (∫ t, h t ^ 2 ∂ν) +
        ((1.9 * E + 26.25 * α ^ 2) * (∫ t, g t ^ 2 ∂ν) -
        (1.4 * E + 26.25 * α ^ 2) * (∫ t, (t * g t) ^ 2 ∂ν)) := by
  intro ν r
  have i₀ : Integrable (fun t => -(2 * α) * (r t * t * selfWRU (t ^ 2) * h t * g t)) ν :=
    self_pair_integrable a ha (by unfold r selfWRU; fun_prop)
  have i₁ : Integrable (fun t => (37 - 10 * p) * α ^ 2 * h t ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have i₂ : Integrable (fun t => (1.9 * E + 26.25 * α ^ 2) * g t ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have i₃ : Integrable (fun t => (1.4 * E + 26.25 * α ^ 2) * (t * g t) ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub i₂ i₃]
  have hadd := integral_add i₁ (i₂.sub i₃)
  simp only [Pi.sub_apply] at hadd
  rw [← hadd]
  refine integral_mono_ae i₀ (i₁.add (i₂.sub i₃)) ?_
  filter_upwards [(self_angular_poles a ha).1] with t ht
  exact gp_cross_point hp hp' he he' t ht (h t) (g t)

end HarmonicMap
