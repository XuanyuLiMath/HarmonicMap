module

public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfLCMoments
public import HarmonicMap.Defs.SelfLCTerms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The costs of the shifted squares

III.6A.1 and III.6A.5 of `main.tex`. Evaluate the integral independent
of the quadratic and isolate the source with zero net divergence.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ


/-- The part of (EV10) coming from the shifts of the two squares. -/
theorem self_lc_cost (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (selfLCCost b v) ν ∧
      (∫ t, selfLCCost b v t ∂ν) =
        14 / 5 * (0.2275 * ‖b‖ ^ 2 - 0.4 * ⟪b, v⟫ + ‖v‖ ^ 2) +
          (5.5 * 45 ^ 2 * 5 / 66 ^ 2) * (31 / 385) * ‖b‖ ^ 2 := by
  intro ν
  let H := fun t : ℝ => t ^ 2 * (1 - 0.8 * t ^ 2) ^ 2
  let c := (5.5 * 45 ^ 2 * 5 / 66 ^ 2 : ℝ)
  have hi : Integrable (fun t => ‖selfLCMean b v t‖ ^ 2) ν := by
    apply self_pair_integrable a ha
    unfold selfLCMean
    fun_prop
  have hj : Integrable H ν := by
    apply self_pair_integrable a ha
    unfold H
    fun_prop
  have e : selfLCCost b v = fun t =>
      14 / 5 * ‖selfLCMean b v t‖ ^ 2 + c * H t * ‖b‖ ^ 2 := by
    ext t
    unfold selfLCCost H c
    ring
  obtain ⟨hm, hs⟩ := self_lc_moments a ha b v
  rw [e]
  refine ⟨(hi.const_mul _).add ((hj.const_mul _).mul_const _), ?_⟩
  rw [integral_add (hi.const_mul _) ((hj.const_mul _).mul_const _), integral_const_mul,
    integral_mul_const, integral_const_mul, hm, show (∫ t, H t ∂ν) = 31 / 385 from hs]

/-- Collect the linear source after removing an exact radial derivative. -/
theorem self_lc_collect {ν : Measure ℝ} {U T A W G C L H D : ℝ → ℝ} {k : ℝ}
    (iU : Integrable U ν) (iT : Integrable T ν) (iA : Integrable A ν) (iW : Integrable W ν)
    (iG : Integrable G ν) (iC : Integrable C ν) (iH : Integrable H ν)
    (iD : Integrable D ν) (eD : (∫ t, D t ∂ν) = 0)
    (e : ∀ᵐ t ∂ν, 14 * U t + 5.5 * T t + A t + W t = G t + C t + L t + H t + k * D t) :
    Integrable G ν ∧ Integrable L ν ∧ Integrable H ν ∧
      14 * (∫ t, U t ∂ν) + 5.5 * (∫ t, T t ∂ν) + (∫ t, A t ∂ν) + (∫ t, W t ∂ν) =
        (∫ t, G t ∂ν) + (∫ t, C t ∂ν) + (∫ t, L t ∂ν) + (∫ t, H t ∂ν) := by
  have h : L =ᵐ[ν] fun t =>
      (14 * U t + 5.5 * T t + A t + W t) - (G t + C t + H t + k * D t) := by
    filter_upwards [e] with t he
    rw [he]
    ring
  have isq := (iU.const_mul 14).fun_add (iT.const_mul 5.5)
  have i₁ := (isq.fun_add iA).fun_add iW
  have i₂ := ((iG.fun_add iC).fun_add iH).fun_add (iD.const_mul k)
  refine ⟨iG, (i₁.sub i₂).congr h.symm, iH, ?_⟩
  rw [integral_congr_ae h, integral_sub i₁ i₂, integral_add (isq.fun_add iA) iW,
    integral_add isq iA, integral_add (iU.const_mul _) (iT.const_mul _),
    integral_add ((iG.fun_add iC).fun_add iH) (iD.const_mul _), integral_add (iG.fun_add iC) iH,
    integral_add iG iC, integral_const_mul, integral_const_mul, integral_const_mul, eD]
  ring

end HarmonicMap
