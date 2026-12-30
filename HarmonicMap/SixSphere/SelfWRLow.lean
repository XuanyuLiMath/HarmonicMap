module

public import HarmonicMap.Defs.SelfWR
public import HarmonicMap.SixSphere.SelfZonalLow
import HarmonicMap.SixSphere.SelfAngularAffine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two low modes of the weak radial profile

III.4A.1–2, `main.tex` lines 13624–13632 and 13708–13778. The mean and
centered second moment determine the projection onto degrees zero and two.
Removing this projection subtracts the squared mass of both coefficients.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Stated once for its uses here and in `SelfFEProjection`, `SelfLKProjection`. -/
theorem self_wr_low_two (t : ℝ) : selfWRC 0 * selfZonal 2 t = t ^ 2 - 1 / 7 := by
  have hc : selfZonalC 0 ^ 2 = 1 / 7 := by rw [self_zonal_c_sq]; norm_num
  have h₀ := self_zonal_step 0 t
  have h₁ := self_zonal_step 1 t
  have hz : selfZonal 0 t = 1 := by rw [selfZonal]
  norm_num only [selfZonalLower, Nat.reduceAdd, Nat.reduceSub, zero_mul, add_zero,
    hz, mul_one] at h₀ h₁
  rw [selfWRC, Nat.zero_add]
  linear_combination -t * h₀ - selfZonalC 0 * h₁ - hc

/-- The constant and quadratic coefficients and the squared mass of the residual in (WR). -/
theorem self_wr_low (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := selfZonalCoeff ν f
    let m := ∫ t, f t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν)
    F 0 = m ∧ selfWRC 0 * F 2 = b / 14 ∧ F 2 ^ 2 = 3 / 16 * b ^ 2 ∧
      (∫ t, (f t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b)) ^ 2 ∂ν) =
        (∫ t, f t ^ 2 ∂ν) - (F 0 ^ 2 + F 2 ^ 2) := by
  intro ν F m b
  have h₀ : F 0 = m := (self_zonal_low ν f).1
  have h₂ : selfWRC 0 * F 2 = b / 14 := by
    unfold b F selfZonalCoeff
    rw [mul_div_cancel_left₀ _ (by norm_num : (14 : ℝ) ≠ 0), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← mul_assoc, self_wr_low_two]
  have hs : F 2 ^ 2 = 3 / 16 * b ^ 2 := by
    have he := congrArg (fun z : ℝ => z ^ 2) h₂
    have hc : selfWRC 0 ^ 2 = 4 / 147 := by norm_num [selfWRC, mul_pow, self_zonal_c_sq]
    rw [mul_pow, hc, div_pow] at he
    linarith only [he]
  refine ⟨h₀, h₂, hs, ?_⟩
  rw [h₀, hs]
  let q := fun t : ℝ => t ^ 2 - 1 / 7
  let c := 21 / 8 * b
  obtain ⟨hν, iq, iqq, hq, hqq⟩ := self_angular_zonal a ha
  have : IsProbabilityMeasure ν := hν
  change Integrable q ν at iq
  change Integrable (fun t => q t * q t) ν at iqq
  change (∫ t, q t ∂ν) = 0 at hq
  change (∫ t, q t * q t ∂ν) = 4 / 147 at hqq
  have cq : Continuous q := (continuous_id.pow 2).sub continuous_const
  have i₁ : Integrable f ν := self_pair_integrable a ha hf
  have i₂ : Integrable (fun t => f t ^ 2) ν := self_pair_integrable a ha (hf.pow 2)
  have iqf : Integrable (fun t => q t * f t) ν := self_pair_integrable a ha (cq.continuousOn.mul hf)
  have il : Integrable (fun t => 2 * m * f t + 2 * c * (q t * f t)) ν :=
    (i₁.const_mul _).add (iqf.const_mul _)
  have isub : Integrable (fun t => f t ^ 2 - (2 * m * f t + 2 * c * (q t * f t))) ν :=
    i₂.sub il
  have ip : Integrable (fun t => m ^ 2 + 2 * m * c * q t) ν :=
    (integrable_const _).add (iq.const_mul _)
  have ir : Integrable (fun t => m ^ 2 + 2 * m * c * q t + c ^ 2 * (q t * q t)) ν :=
    ip.add (iqq.const_mul _)
  calc
    _ = ∫ t, f t ^ 2 - (2 * m * f t + 2 * c * (q t * f t)) +
        (m ^ 2 + 2 * m * c * q t + c ^ 2 * (q t * q t)) ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only [q, c]
      ring
    _ = _ := by
      rw [integral_add isub ir, integral_sub i₂ il,
        integral_add (i₁.const_mul _) (iqf.const_mul _),
        integral_add ip (iqq.const_mul _),
        integral_add (integrable_const _) (iq.const_mul _),
        integral_const, probReal_univ, one_smul]
      simp only [integral_const_mul, hq, hqq]
      unfold c b m q
      ring

end HarmonicMap
