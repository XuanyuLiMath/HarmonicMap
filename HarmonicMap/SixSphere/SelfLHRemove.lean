module

public import HarmonicMap.SixSphere.SelfLHDifference
public import HarmonicMap.SixSphere.SelfLHInner
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# Orthogonality in the high-mean interaction

III.6B.1 of `main.tex`. Replacing the radius times the quadratic
by its residual costs nothing in the pairing with the high mean.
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

/-- The projection step in (EV3) for an arbitrary even-mode residual of the mean. -/
theorem self_lh_remove (a : 𝔼) (ha : ‖a‖ = 1) (S : 𝕄) {F : ℝ → 𝔽} {B : ℝ → 𝓑}
    (hf : ContinuousOn F (Icc (-1) 1)) (hb : ContinuousOn B (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let W := selfModeContract (selfLBField S)
    let Y := fun t k => selfLHRem ν (fun z => B z k) t
    let J := fun t => 216 * ⟪W, selfModeAxis (F t) (Y t)⟫
    (∀ p : 𝔽, (∫ t, ⟪p, F t⟫ ∂ν) = 0 ∧ (∫ t, (t ^ 2 - 1 / 7) * ⟪p, F t⟫ ∂ν) = 0) →
      Integrable J ν ∧ (∫ t, selfLCHigh S (F t) t (B t) ∂ν) = ∫ t, J t ∂ν := by
  intro ν W Y J ho
  obtain ⟨p, q, h⟩ := self_lh_difference ν S B
  have cy (k : Fin 6) : ContinuousOn (fun t => Y t k) (Icc (-1) 1) :=
    self_lh_continuous ν (continuousOn_pi.mp hb k)
  have cY : ContinuousOn Y (Icc (-1) 1) := continuousOn_pi.mpr cy
  have iJ : Integrable J ν := self_pair_integrable a ha (by unfold J selfModeAxis; fun_prop)
  have ip : Integrable (fun t => ⟪p, F t⟫) ν := self_pair_integrable a ha (by fun_prop)
  have iq : Integrable (fun t => (t ^ 2 - 1 / 7) * ⟪q, F t⟫) ν :=
    self_pair_integrable a ha (by fun_prop)
  refine ⟨iJ, ?_⟩
  have h' (t : ℝ) : selfLCHigh S (F t) t (B t) =
      J t + ⟪p, F t⟫ + (t ^ 2 - 1 / 7) * ⟪q, F t⟫ := h t (F t)
  simp_rw [h']
  have iJp : Integrable (fun t => J t + ⟪p, F t⟫) ν := iJ.add ip
  rw [integral_add iJp iq, integral_add iJ ip, (ho p).1, (ho q).2, add_zero, add_zero]

end HarmonicMap
