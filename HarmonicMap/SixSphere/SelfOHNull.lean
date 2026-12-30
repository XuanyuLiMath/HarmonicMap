module

public import HarmonicMap.SixSphere.SelfOHWeights
public import HarmonicMap.SixSphere.SelfOHCentered
public import HarmonicMap.SixSphere.SelfGapProjection
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero integral terms in the trace estimate

III.5E.3 of `main.tex`. Use the exact height projection and
both polarizations for the two centered weights.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Both integration by parts corrections and the remaining linear term sum to zero. -/
theorem self_oh_null (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    (g q m : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let c := 7 * (∫ t, t * f t ∂ν)
    let R := fun t => f t - c * t
    let K := fun t => D t - s t * dslope f 0 t
    let r := fun t => Real.sqrt (s t)
    let Q := fun t => selfOHQ (r t)
    let Z := fun t => Q t + (19 - 6 * r t ^ 2) * 487 / 72 - 1155 / 63
    let A := fun t => -t * r t * selfOHQ' (r t)
    let E := fun t => A t + 12 * t * r t ^ 2 * 487 / 72
    let U := fun t => 2 * t * Q t * K t * R t - ((6 - 9 * s t) * Q t - t * A t) * R t ^ 2
    let V := fun t => t ^ 2 * Z t * K t - ((6 - 9 * s t) * Z t - t * E t) * R t * t
    let W := fun t => 2 * c * (m - 1 + 2.68 * g) * (t * R t) - q * U t - 2 * q * c * V t
    Integrable W ν ∧ (∫ t, W t ∂ν) = 0 := by
  intro ν s c R K r Q Z A E U V W
  obtain ⟨cQ, cZ, cA, cE, dQ, dZ⟩ := self_oh_weights
  have h₀ : f 0 = 0 := by
    have h := he 0 (by norm_num)
    rw [neg_zero] at h
    linarith only [h]
  obtain ⟨iU, hU, -, -⟩ := self_oh_centered a ha hf hD h₀ hd cQ cA dQ c
  obtain ⟨-, -, iV, hV⟩ := self_oh_centered a ha hf hD h₀ hd cZ cE dZ c
  let b := 2 * c * (m - 1 + 2.68 * g)
  have cR : ContinuousOn R (Icc (-1) 1) := hf.sub (continuousOn_const.mul continuousOn_id)
  have iR : Integrable (fun t => t * R t) ν := self_pair_integrable a ha (continuousOn_id.mul cR)
  have hR : (∫ t, t * R t ∂ν) = 0 := (self_gap_projection a ha hf).2.2.2.2
  have iu : Integrable U ν := iU
  have iv : Integrable V ν := iV
  have hu : (∫ t, U t ∂ν) = 0 := hU
  have hv : (∫ t, V t ∂ν) = 0 := hV
  have iL : Integrable (fun t => b * (t * R t) - q * U t) ν :=
    (iR.const_mul b).sub (iu.const_mul q)
  refine ⟨iL.sub (iv.const_mul _), ?_⟩
  change (∫ t, b * (t * R t) - q * U t - 2 * q * c * V t ∂ν) = 0
  rw [integral_sub iL (iv.const_mul _), integral_sub (iR.const_mul b) (iu.const_mul q),
    integral_const_mul, integral_const_mul, integral_const_mul, hR, hu, hv]
  ring

end HarmonicMap
