module

public import HarmonicMap.Defs.SelfLM
public import HarmonicMap.Defs.SelfLCTerms
import HarmonicMap.SixSphere.SelfHBEven
import HarmonicMap.SixSphere.SelfHBContinuous
import HarmonicMap.SixSphere.SelfOCHeight
import Mathlib.Tactic.Ring

/-!
# Integrability of the original angular quadratic

III.6B.2 of `main.tex`, (EV5). Use the even decomposition of (EC3)
to separate the continuous angular terms from the terms with the
inverse squared radius.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Both the original form and the pure lowering squares are integrable in height. -/
theorem self_lm_integrable (a : 𝔼) (ha : ‖a‖ = 1) {B T : ℝ → 𝓑}
    (hb : ContinuousOn B (Icc (-1) 1)) (ht : ContinuousOn T (Icc (-1) 1)) (p g δ c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    Integrable (fun t => selfECForm p (r t) g δ c (B t) (T t)) ν ∧
      Integrable (fun t => selfLCPure (B t) (T t)) ν := by
  intro ν r
  have cy := (self_hb_step_continuous 1 (selfModeV 2)⁻¹ hb).norm.pow 2
  have ct := (self_hb_step_continuous 1 (selfModeV 2)⁻¹ ht).norm.pow 2
  refine ⟨?_, self_pair_integrable a ha
    (((continuousOn_const (c := (14 : ℝ))).mul cy).add
      ((continuousOn_const (c := (5.5 : ℝ))).mul ct))⟩
  let M := fun t => ∑ k, ‖B t k‖ ^ 2
  have iM : Integrable (fun t => (12 / (1 - t ^ 2) - 1.52 - c) * M t) ν := by
    refine (self_ec_radial a ha 12 (-1.52 - c) (self_hb_mass_continuous hb)).congr ?_
    filter_upwards with t
    change (12 / (1 - t ^ 2) + (-1.52 - c)) * M t = (12 / (1 - t ^ 2) - 1.52 - c) * M t
    ring
  have iU := self_oc_inverse a ha (self_hb_mass_continuous ht)
  have iR := (iM.add iU).const_mul (g + δ)
  have iH := self_pair_integrable a ha (self_hb_continuous false p hb ht)
  refine ((iH.add iR).sub (self_ec_quadratic a ha g hb ht)).congr ?_
  filter_upwards [(self_angular_poles a ha).1] with t h
  have he := self_hb_even p (r t) g δ c (B t) (T t)
  dsimp only at he
  rw [show r t ^ 2 = 1 - t ^ 2 from Real.sq_sqrt h.le] at he
  exact he

end HarmonicMap
