module

public import HarmonicMap.SixSphere.SelfGapHeight
public import Mathlib.Analysis.Calculus.DSlope
import HarmonicMap.SixSphere.SelfGapOdd
import HarmonicMap.SixSphere.SelfGapQuotient
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two odd energy identities in the signed height law

III.2D.1, `main.tex` lines 11587–11620, (2D.1) and (Ax). The density
of height contributes two powers of squared radius. The affine weight
therefore combines the interval identities at exponents two and three.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem odd_height_transfer (a : 𝔼) (ha : ‖a‖ = 1) (n : ℕ)
    {f D : ℝ → ℝ} (h₀ : f 0 = 0) (R : ℝ → ℝ → ℝ)
    (h : (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (n + 2) * D t ^ 2) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (n + 2) * R t (f t / t)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (1 - t ^ 2) ^ n * D t ^ 2 ∂ν) =
      ∫ t, (1 - t ^ 2) ^ n * R t (dslope f 0 t) ∂ν := by
  intro ν
  have hw (G : ℝ → ℝ) : (∫ t, (1 - t ^ 2) ^ n * G t ∂ν) =
      15 / 16 * ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (n + 2) * G t := by
    simpa only [mul_zero, pow_zero, one_mul] using self_gap_height_weight a ha 0 n G
  rw [hw (fun t => D t ^ 2), h, ← hw (fun t => R t (f t / t))]
  refine integral_congr_ae ?_
  filter_upwards [self_pair_ae a ha] with t ht
  rw [dslope_of_ne f ht, slope_def_field, h₀, sub_zero, sub_zero]

private theorem odd_height_combine (a : 𝔼) (ha : ‖a‖ = 1) (B : ℝ)
    {D L M V C : ℝ → ℝ} (hD : ContinuousOn D (Icc (-1) 1))
    (hL : ContinuousOn L (Icc (-1) 1)) (hM : ContinuousOn M (Icc (-1) 1))
    (hV : ContinuousOn V (Icc (-1) 1)) (hC : ContinuousOn C (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let W := fun t => B + 1.14 * s t
    (∫ t, D t ^ 2 ∂ν) = (∫ t, L t + V t ∂ν) →
    (∫ t, s t * D t ^ 2 ∂ν) = (∫ t, s t * (M t + V t) ∂ν) →
    (∀ t, B * L t + 1.14 * s t * M t = C t) →
    (∫ t, W t * D t ^ 2 ∂ν) = (∫ t, C t ∂ν) + ∫ t, W t * V t ∂ν := by
  intro ν s W h₀ h₁ hc
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cw : ContinuousOn W (Icc (-1) 1) :=
    continuousOn_const.add (continuousOn_const.mul cs)
  have iD : Integrable (fun t => D t ^ 2) ν := self_pair_integrable a ha (hD.pow 2)
  have isD : Integrable (fun t => s t * D t ^ 2) ν := self_pair_integrable a ha (cs.mul (hD.pow 2))
  have iL : Integrable (fun t => L t + V t) ν := self_pair_integrable a ha (hL.add hV)
  have iM : Integrable (fun t => s t * (M t + V t)) ν :=
    self_pair_integrable a ha (cs.mul (hM.add hV))
  have iV : Integrable (fun t => W t * V t) ν := self_pair_integrable a ha (cw.mul hV)
  have hw (t : ℝ) : W t * D t ^ 2 = B * D t ^ 2 + 1.14 * (s t * D t ^ 2) := by
    rw [show W t = B + 1.14 * s t from rfl, add_mul, mul_assoc]
  simp_rw [hw]
  rw [integral_add (iD.const_mul B) (isD.const_mul 1.14), integral_const_mul,
    integral_const_mul, h₀, h₁, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (iL.const_mul B) (iM.const_mul 1.14),
    ← integral_add (self_pair_integrable a ha hC) iV]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [← hc]
  unfold W
  ring

/-- The two exact divisions of the odd energy with the same affine weight. -/
theorem self_gap_odd_height (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) (B : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let q := dslope f 0
    let W := fun t => B + 1.14 * s t
    (∫ t, W t * D t ^ 2 ∂ν) = (∫ t, (5 * B + 7 * 1.14 * s t) * f t ^ 2 ∂ν) +
      (∫ t, W t * (D t - q t) ^ 2 ∂ν) ∧
    (∫ t, W t * D t ^ 2 ∂ν) = (∫ t, (8 * B * s t + 10 * 1.14 * s t ^ 2) * f t ^ 2 ∂ν) +
      (∫ t, W t * (D t - s t * q t) ^ 2 ∂ν) := by
  intro ν s q W
  have h₀ : f 0 = 0 := by
    have h := he 0 (by norm_num)
    rw [neg_zero] at h
    linarith only [h]
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cq : ContinuousOn q (Icc (-1) 1) := (self_gap_quotient hf hD he hd).1
  constructor
  · refine odd_height_combine a ha B (L := fun t => 5 * f t ^ 2)
      (M := fun t => 7 * f t ^ 2) (V := fun t => (D t - q t) ^ 2)
      (C := fun t => (5 * B + 7 * 1.14 * s t) * f t ^ 2) hD
      (continuousOn_const.mul (hf.pow 2)) (continuousOn_const.mul (hf.pow 2))
      ((hD.sub cq).pow 2)
      ((continuousOn_const.add (continuousOn_const.mul cs)).mul (hf.pow 2)) ?_ ?_ ?_
    · simpa only [pow_zero, one_mul] using odd_height_transfer a ha 0 (D := D) h₀
        (fun t z => 5 * f t ^ 2 + (D t - z) ^ 2) (by
          have h := self_gap_odd_first 2 hf hD h₀ hd
          norm_num at h
          exact h)
    · simpa only [pow_one] using odd_height_transfer a ha 1 (D := D) h₀
        (fun t z => 7 * f t ^ 2 + (D t - z) ^ 2) (by
          have h := self_gap_odd_first 3 hf hD h₀ hd
          norm_num at h
          exact h)
    · intro t
      ring
  · refine odd_height_combine a ha B (L := fun t => 8 * s t * f t ^ 2)
      (M := fun t => 10 * s t * f t ^ 2) (V := fun t => (D t - s t * q t) ^ 2)
      (C := fun t => (8 * B * s t + 10 * 1.14 * s t ^ 2) * f t ^ 2) hD
      ((continuousOn_const.mul cs).mul (hf.pow 2)) ((continuousOn_const.mul cs).mul (hf.pow 2))
      ((hD.sub (cs.mul cq)).pow 2)
      (((continuousOn_const.mul cs).add (continuousOn_const.mul (cs.pow 2))).mul (hf.pow 2))
      ?_ ?_ ?_
    · simpa only [pow_zero, one_mul] using odd_height_transfer a ha 0 (D := D) h₀
        (fun t z => 8 * s t * f t ^ 2 + (D t - s t * z) ^ 2) (by
          have h := self_gap_odd_second 2 hf hD h₀ hd
          norm_num at h
          exact h)
    · simpa only [pow_one] using odd_height_transfer a ha 1 (D := D) h₀
        (fun t z => 10 * s t * f t ^ 2 + (D t - s t * z) ^ 2) (by
          have h := self_gap_odd_second 3 hf hD h₀ hd
          norm_num at h
          exact h)
    · intro t
      ring

end HarmonicMap
