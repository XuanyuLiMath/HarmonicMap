module

public import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.Analysis.IntegralCauchySchwarz
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pairing against the odd remainder in (WR4)

III.4B.6, `main.tex` lines 14445–14515. The first moment of the
remainder vanishes, so subtract the height component of the test
before applying Cauchy–Schwarz.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Cauchy–Schwarz after removing the height component in (4B.3). -/
theorem self_wr_four_projection (a : 𝔼) (ha : ‖a‖ = 1) {f e : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (he : ContinuousOn e (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, t * e t ∂ν) = 0 →
      (∫ t, t * f t * e t ∂ν) ^ 2 ≤
        ((∫ t, t ^ 2 * f t ^ 2 ∂ν) - 7 * (∫ t, t ^ 2 * f t ∂ν) ^ 2) * (∫ t, e t ^ 2 ∂ν) := by
  intro ν hz
  let m := ∫ t, t ^ 2 * f t ∂ν
  let g := fun t => t * f t - 7 * m * t
  have cg : ContinuousOn g (Icc (-1) 1) :=
    (continuousOn_id.mul hf).sub (continuousOn_const.mul continuousOn_id)
  have hp : (∫ t, g t * e t ∂ν) = ∫ t, t * f t * e t ∂ν := by
    have i₁ : Integrable (fun t => t * f t * e t) ν :=
      self_pair_integrable a ha ((continuousOn_id.mul hf).mul he)
    have i₂ : Integrable (fun t => t * e t) ν := self_pair_integrable a ha (continuousOn_id.mul he)
    calc
      _ = ∫ t, t * f t * e t - 7 * m * (t * e t) ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        unfold g
        ring
      _ = _ := by rw [integral_sub i₁ (i₂.const_mul _), integral_const_mul, hz, mul_zero, sub_zero]
  have hs : (∫ t, g t ^ 2 ∂ν) = (∫ t, t ^ 2 * f t ^ 2 ∂ν) - 7 * m ^ 2 := by
    have h₂ : (∫ t, t ^ 2 ∂ν) = 1 / 7 := by
      simpa only [pow_one] using (self_even_moments a ha 1).2.1.trans
        (show _ = (1 : ℝ) / 7 by norm_num)
    have i₀ : Integrable (fun t => t ^ 2) ν := self_pair_integrable a ha (continuousOn_id.pow 2)
    have i₁ : Integrable (fun t => t ^ 2 * f t) ν :=
      self_pair_integrable a ha ((continuousOn_id.pow 2).mul hf)
    have i₂ : Integrable (fun t => t ^ 2 * f t ^ 2) ν :=
      self_pair_integrable a ha ((continuousOn_id.pow 2).mul (hf.pow 2))
    have i₃ : Integrable (fun t => t ^ 2 * f t ^ 2 - 14 * m * (t ^ 2 * f t)) ν :=
      i₂.sub (i₁.const_mul _)
    calc
      _ = ∫ t, t ^ 2 * f t ^ 2 - 14 * m * (t ^ 2 * f t) + (7 * m) ^ 2 * t ^ 2 ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        unfold g
        ring
      _ = _ := by
        rw [integral_add i₃ (i₀.const_mul _), integral_sub i₂ (i₁.const_mul _)]
        simp only [integral_const_mul, h₂]
        unfold m
        ring
  rw [← hp, ← hs]
  exact sq_integral_le_of_sq_le (self_pair_integrable a ha (cg.mul he))
    (self_pair_integrable a ha (cg.pow 2)) (self_pair_integrable a ha (he.pow 2))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) fun t => (mul_pow (g t) (e t) 2).le

/-- Radius-weighted version for the projections of zrA and zrM in (4B.3). -/
theorem self_wr_four_radius (a : 𝔼) (ha : ‖a‖ = 1) {f e : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (he : ContinuousOn e (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, t * e t ∂ν) = 0 →
      (∫ t, t * r t * f t * e t ∂ν) ^ 2 ≤
        ((∫ t, t ^ 2 * (1 - t ^ 2) * f t ^ 2 ∂ν) - 7 * (∫ t, t ^ 2 * r t * f t ∂ν) ^ 2) *
          (∫ t, e t ^ 2 ∂ν) := by
  intro ν r hz
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hrf : ContinuousOn (fun t => r t * f t) (Icc (-1) 1) := cr.continuousOn.mul hf
  have hs : (∫ t, t ^ 2 * (r t * f t) ^ 2 ∂ν) = ∫ t, t ^ 2 * (1 - t ^ 2) * f t ^ 2 ∂ν := by
    apply integral_congr_ae
    filter_upwards [(self_angular_poles a ha).1] with t ht
    rw [mul_pow, show r t ^ 2 = _ from Real.sq_sqrt ht.le, mul_assoc]
  have h := self_wr_four_projection a ha hrf he hz
  rw [hs] at h
  simpa only [mul_assoc] using h

end HarmonicMap
