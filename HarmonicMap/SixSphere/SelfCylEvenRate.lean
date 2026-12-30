module

public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.SelfWJIntegrable
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rates at angular degree two

III.4E.3 of `main.tex`, lines 15336–15350. The round energy controls the
angular potential after removing the meridian energy. For the odd
coefficient the meridian gap contributes four units of mass at the
two-thirds energy rate.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem cyl_rate (a : 𝔼) (ha : ‖a‖ = 1)
    {V D : ℝ → 𝓗} (hV : ContinuousOn V (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (p : ℕ → 𝓛) (b q c d : ℝ) (hc : 0 ≤ c) (hbc : b = c * 12) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun t => (‖D t‖ ^ 2 + sphericalEigenvalue 5 2 * ‖V t‖ ^ 2) / (1 - t ^ 2)
    HasSum (fun j => ‖p j‖ ^ 2) (∫ t, ‖V t‖ ^ 2 ∂ν) →
    Integrable A ν → Summable (fun j => sphericalEigenvalue 6 j * ‖p j‖ ^ 2) →
    (∫ t, A t ∂ν) ≤ (∑' j, sphericalEigenvalue 6 j * ‖p j‖ ^ 2) →
    (d - q) * (∫ t, ‖V t‖ ^ 2 ∂ν) ≤ c * (∫ t, ‖D t‖ ^ 2 / (1 - t ^ 2) ∂ν) →
    Integrable (fun t => (b / Real.sqrt (1 - t ^ 2) ^ 2 - q) * ‖V t‖ ^ 2) ν ∧
      (∫ t, (b / Real.sqrt (1 - t ^ 2) ^ 2 - q) * ‖V t‖ ^ 2 ∂ν) ≤
        ∑' j, (c * sphericalEigenvalue 6 j - d) * ‖p j‖ ^ 2 := by
  intro ν A hm hi hs hb hgap
  let W := fun t => ‖D t‖ ^ 2 / (1 - t ^ 2)
  have hW : Integrable W ν := by
    have hd : ContinuousOn (fun t => ‖D t‖ ^ 2) (Icc (-1) 1) := hD.norm.pow 2
    refine (self_wj_integrable a ha (continuous_const (y := 0)) hd 1).congr ?_
    exact ae_of_all _ fun t => by simp only [W, zero_add, mul_one, div_eq_inv_mul]
  have hM : Integrable (fun t => ‖V t‖ ^ 2) ν := self_pair_integrable a ha (hV.norm.pow 2)
  have hsub : Integrable (fun t => A t - W t) ν := hi.sub hW
  have he : (fun t => (b / Real.sqrt (1 - t ^ 2) ^ 2 - q) * ‖V t‖ ^ 2) =ᵐ[ν]
      fun t => c * (A t - W t) - q * ‖V t‖ ^ 2 := by
    have hL : sphericalEigenvalue 5 2 = 12 := by norm_num [sphericalEigenvalue]
    filter_upwards [(self_angular_poles a ha).1] with t ht
    unfold A W
    rw [Real.sq_sqrt ht.le, hL, hbc]
    ring
  have hsum : HasSum (fun j => (c * sphericalEigenvalue 6 j - d) * ‖p j‖ ^ 2)
      (c * (∑' j, sphericalEigenvalue 6 j * ‖p j‖ ^ 2) - d * (∫ t, ‖V t‖ ^ 2 ∂ν)) := by
    refine ((hs.hasSum.mul_left c).sub (hm.mul_left d)).congr_fun fun j => ?_
    ring
  refine ⟨((hsub.const_mul c).sub (hM.const_mul q)).congr he.symm, ?_⟩
  rw [hsum.tsum_eq, integral_congr_ae he, integral_sub (hsub.const_mul c) (hM.const_mul q),
    integral_const_mul, integral_const_mul, integral_sub hi hW]
  change (d - q) * (∫ t, ‖V t‖ ^ 2 ∂ν) ≤ c * (∫ t, W t ∂ν) at hgap
  linarith only [mul_le_mul_of_nonneg_left hb hc, hgap]

/-- The even coefficient uses the full round energy less 11.26 times the mass. -/
theorem self_cyl_even_rate (a : 𝔼) (ha : ‖a‖ = 1)
    {V D : ℝ → 𝓗} (hV : ContinuousOn V (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (p : ℕ → 𝓛) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun t => (‖D t‖ ^ 2 + sphericalEigenvalue 5 2 * ‖V t‖ ^ 2) / (1 - t ^ 2)
    HasSum (fun j => ‖p j‖ ^ 2) (∫ t, ‖V t‖ ^ 2 ∂ν) →
    Integrable A ν → Summable (fun j => sphericalEigenvalue 6 j * ‖p j‖ ^ 2) →
    (∫ t, A t ∂ν) ≤ (∑' j, sphericalEigenvalue 6 j * ‖p j‖ ^ 2) →
    Integrable (fun t => (12 / Real.sqrt (1 - t ^ 2) ^ 2 - 11.26) * ‖V t‖ ^ 2) ν ∧
      (∫ t, (12 / Real.sqrt (1 - t ^ 2) ^ 2 - 11.26) * ‖V t‖ ^ 2 ∂ν) ≤
        ∑' j, (sphericalEigenvalue 6 j - 11.26) * ‖p j‖ ^ 2 := by
  intro ν A hm hi hs hb
  have hgap : 0 ≤ ∫ t, ‖D t‖ ^ 2 / (1 - t ^ 2) ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact div_nonneg (sq_nonneg _) ht.le
  have h := cyl_rate a ha hV hD p 12 11.26 1 11.26 zero_le_one (one_mul _).symm hm hi hs hb
  simpa only [one_mul] using h (by rw [sub_self, zero_mul, one_mul]; exact hgap)

/-- The odd coefficient uses two thirds of the energy and the meridian gap. -/
theorem self_cyl_odd_rate (a : 𝔼) (ha : ‖a‖ = 1)
    {V D : ℝ → 𝓗} (hV : ContinuousOn V (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (p : ℕ → 𝓛) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun t => (‖D t‖ ^ 2 + sphericalEigenvalue 5 2 * ‖V t‖ ^ 2) / (1 - t ^ 2)
    HasSum (fun j => ‖p j‖ ^ 2) (∫ t, ‖V t‖ ^ 2 ∂ν) →
    Integrable A ν → Summable (fun j => sphericalEigenvalue 6 j * ‖p j‖ ^ 2) →
    (∫ t, A t ∂ν) ≤ (∑' j, sphericalEigenvalue 6 j * ‖p j‖ ^ 2) →
    6 * (∫ t, ‖V t‖ ^ 2 ∂ν) ≤ (∫ t, ‖D t‖ ^ 2 / (1 - t ^ 2) ∂ν) →
    Integrable (fun t => (8 / Real.sqrt (1 - t ^ 2) ^ 2 - 2) * ‖V t‖ ^ 2) ν ∧
      (∫ t, (8 / Real.sqrt (1 - t ^ 2) ^ 2 - 2) * ‖V t‖ ^ 2 ∂ν) ≤
        ∑' j, (2 / 3 * sphericalEigenvalue 6 j - 6) * ‖p j‖ ^ 2 := by
  intro ν A hm hi hs hb hgap
  apply cyl_rate a ha hV hD p 8 2 (2 / 3) 6 (by norm_num) (by norm_num) hm hi hs hb
  linarith only [hgap]

end HarmonicMap
