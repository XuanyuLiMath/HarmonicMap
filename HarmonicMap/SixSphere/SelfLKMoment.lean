module

public import HarmonicMap.Defs.SelfLK
public import HarmonicMap.SixSphere.SelfLEProj
import HarmonicMap.SixSphere.SelfLKProjection
import HarmonicMap.SixSphere.SelfWRSixProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The radius moment in the low quadratic block

III.6B.2 of `main.tex`, (EV5). Only the high part of rQ pairs with
the residual. Its squared norm gives the cost of keeping three
quarters of the low pairing.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem lk_moment_high (a : 𝔼) (ha : ‖a‖ = 1) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun t => f t - selfLEProj ν f t
    (∫ t, g t * H t ∂ν) ^ 2 ≤
      (∫ t, (g t - selfLEProj ν g t) ^ 2 ∂ν) * (∫ t, H t ^ 2 ∂ν) := by
  intro ν H
  have cH : ContinuousOn H (Icc (-1) 1) :=
    hf.sub (self_le_proj_continuous ν f).continuousOn
  obtain ⟨h₀, h₂, -⟩ := self_le_residual a ha hf
  refine (self_wr_six_projection a ha hg cH h₀ h₂).trans_eq ?_
  rw [(self_le_residual a ha hg).2.2, (self_le_proj a ha g).2.2]
  ring

/-- The positive moment correction after eliminating the high pairing in (EV5). -/
theorem self_lk_moment (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Q := selfZonal 2
    let m := selfZonalCoeff ν f 0
    let n := selfZonalCoeff ν f 2
    let H := fun t => f t - selfLEProj ν f t
    0.75 * (selfLKZero ν * m + selfLKTwo ν * n) ^ 2 -
      3 * selfLKRest ν * (∫ t, H t ^ 2 ∂ν) ≤ (∫ t, r t * Q t * f t ∂ν) ^ 2 := by
  intro ν r Q m n H
  let g := fun t => r t * Q t
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have cq : Continuous Q := self_zonal_continuous 2
  have cg : ContinuousOn g (Icc (-1) 1) := (cr.mul cq).continuousOn
  have cH : ContinuousOn H (Icc (-1) 1) :=
    hf.sub (self_le_proj_continuous ν f).continuousOn
  obtain ⟨h₀, h₂, hR⟩ := self_lk_rq a ha
  have e₀ : (∫ t, g t ∂ν) = selfLKZero ν := (self_zonal_low ν g).1.symm.trans h₀
  have e₂ : (∫ t, Q t * g t ∂ν) = selfLKTwo ν := h₂
  have i₀ : Integrable (fun t => m * g t) ν := (self_pair_integrable a ha cg).const_mul m
  have i₂ : Integrable (fun t => n * (Q t * g t)) ν :=
    (self_pair_integrable a ha (cq.continuousOn.mul cg)).const_mul n
  have iL : Integrable (fun t => m * g t + n * (Q t * g t)) ν := i₀.add i₂
  have iH : Integrable (fun t => g t * H t) ν := self_pair_integrable a ha (cg.mul cH)
  have e : (∫ t, r t * Q t * f t ∂ν) =
      selfLKZero ν * m + selfLKTwo ν * n + (∫ t, g t * H t ∂ν) := by
    calc
      _ = ∫ t, m * g t + n * (Q t * g t) + g t * H t ∂ν := by
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        have hp : selfLEProj ν f t = m + n * Q t := self_lk_proj a ha hf t
        dsimp only [H, g]
        rw [hp]
        ring
      _ = _ := by
        rw [integral_add iL iH, integral_add i₀ i₂, integral_const_mul,
          integral_const_mul, e₀, e₂]
        ring
  have h : (∫ t, g t * H t ∂ν) ^ 2 ≤ selfLKRest ν * (∫ t, H t ^ 2 ∂ν) :=
    (lk_moment_high a ha hf cg).trans_eq (congrArg (· * (∫ t, H t ^ 2 ∂ν)) hR)
  rw [e]
  linarith only [h, sq_nonneg ((selfLKZero ν * m + selfLKTwo ν * n) / 2 +
    2 * (∫ t, g t * H t ∂ν))]

end HarmonicMap
