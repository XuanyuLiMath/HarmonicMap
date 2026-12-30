module

public import HarmonicMap.SixSphere.SelfOCHeight
import HarmonicMap.SixSphere.SelfGapOdd
import HarmonicMap.SixSphere.SelfGapQuotient
import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfWRBessel
import HarmonicMap.SixSphere.SelfZonalParseval
import HarmonicMap.SixSphere.SelfZonalParity
import HarmonicMap.SixSphere.SelfZonalLow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The inverse squared-radius gap on odd profiles

III.5E.2 of `main.tex`, after (OC6). Projecting off height removes the
first odd degree. Completing the radial square subtracts six from the
first remaining round eigenvalue, twenty-four.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem oh_round (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, t * f t ∂ν) = 0 →
      24 * (∫ t, f t ^ 2 ∂ν) ≤ ∫ t, D t ^ 2 / (1 - t ^ 2) ∂ν := by
  intro ν hp
  obtain ⟨L, hL, hle⟩ := self_wr_bessel a ha hf hD hd
  refine le_trans (hasSum_le ?_ ((self_zonal_parseval a ha hf).mul_left 24) hL) hle
  intro j
  change 24 * selfZonalCoeff ν f j ^ 2 ≤ selfWRLambda j * selfZonalCoeff ν f j ^ 2
  by_cases hj : 3 ≤ j
  · have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold selfWRLambda
    linarith only [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j : ℝ) + 8 by positivity)]
  have hzero : selfZonalCoeff ν f j = 0 := by
    by_cases h : j = 1
    · rw [h, (self_zonal_low ν f).2, hp, mul_zero]
    · exact (self_zonal_odd a ha he j (by rw [Nat.even_iff]; omega)).1
  rw [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]

/-- The third gap following (OC6), with the same derivative as in (Ax). -/
theorem self_oh_eighteen (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let c := 7 * (∫ t, t * f t ∂ν)
    let R := fun t => f t - c * t
    let K := fun t => D t - s t * dslope f 0 t
    Integrable (fun t => K t ^ 2 / s t) ν ∧
      18 * (∫ t, R t ^ 2 ∂ν) ≤ ∫ t, K t ^ 2 / s t ∂ν := by
  intro ν s c R K
  let E := fun t => D t - c * s t
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cR : ContinuousOn R (Icc (-1) 1) := hf.sub (continuousOn_const.mul continuousOn_id)
  have cE : ContinuousOn E (Icc (-1) 1) := hD.sub (continuousOn_const.mul cs)
  have cK : ContinuousOn K (Icc (-1) 1) :=
    hD.sub (cs.mul (self_gap_quotient hf hD he hd).1)
  have iK : Integrable (fun t => K t ^ 2 / s t) ν := self_oc_inverse a ha (cK.pow 2)
  refine ⟨iK, ?_⟩
  have hz : f 0 = 0 := by
    have h := he 0 (by norm_num)
    rw [neg_zero] at h
    linarith only [h]
  have hder (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt R (E t / (1 - t ^ 2)) t := by
    have h : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    refine ((hd t ht).sub ((hasDerivAt_id' t).const_mul c)).congr_deriv ?_
    unfold E s
    field_simp
  have hodd (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : R (-t) = -R t := by
    unfold R
    rw [he t ht]
    ring
  have hp : (∫ t, t * R t ∂ν) = 0 := by
    have h₂ : (∫ t, t ^ 2 ∂ν) = 1 / 7 := by
      have h := (self_even_moments a ha 1).2.1
      norm_num at h
      exact h
    have hi : Integrable (fun t => t * f t) ν :=
      self_pair_integrable a ha (continuousOn_id.mul hf)
    have hj : Integrable (fun t => t ^ 2) ν :=
      self_pair_integrable a ha (continuousOn_id.pow 2)
    simp_rw [show ∀ t, t * R t = t * f t - c * t ^ 2 by intro t; unfold R; ring]
    rw [integral_sub hi (hj.const_mul c), integral_const_mul, h₂]
    unfold c
    ring
  have hround := oh_round a ha cR cE hodd hder hp
  have hsq := self_gap_odd_second 1 cR cE (by simp [R, hz]) hder
  norm_num only [Nat.cast_one, pow_one, show (2 * 1 + 4 : ℝ) = 6 by norm_num] at hsq
  let G := fun t => 6 * s t * R t ^ 2 + (E t - s t * (R t / t)) ^ 2
  have hsum : (fun t => G t / s t) =ᵐ[ν] fun t => 6 * R t ^ 2 + K t ^ 2 / s t := by
    filter_upwards [self_pair_ae a ha, (self_angular_poles a ha).1] with t ht ht'
    have hs : 0 < s t := ht'
    have hK : E t - s t * (R t / t) = K t := by
      unfold E R K
      rw [dslope_of_ne f ht, slope_def_module, hz, sub_zero, sub_zero, smul_eq_mul]
      field_simp
      ring
    unfold G
    rw [hK]
    field_simp
  have henergy : (∫ t, E t ^ 2 / (1 - t ^ 2) ∂ν) = ∫ t, G t / s t ∂ν := by
    rw [self_oc_density a ha (fun t => E t ^ 2), self_oc_density a ha G]
    exact congrArg (fun u : ℝ => 15 / 16 * u) hsq
  have iR : Integrable (fun t => R t ^ 2) ν := self_pair_integrable a ha (cR.pow 2)
  rw [henergy, integral_congr_ae hsum, integral_add (iR.const_mul 6) iK,
    integral_const_mul] at hround
  linarith only [hround]

end HarmonicMap
