module

public import HarmonicMap.SixSphere.SelfLHSubspace
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The angular quadratic with six target coordinates

III.6B.1 of `main.tex`. Sum (EV3) over target coordinates,
keeping a separate second-mode subtraction for each one.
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

/-- The cost of the residual in the second angular harmonic space. -/
theorem self_lh_cost (a : 𝔼) (ha : ‖a‖ = 1) {B T : ℝ → 𝓑}
    (hb : ContinuousOn B (Icc (-1) 1)) (ht : ContinuousOn T (Icc (-1) 1))
    (hm : ∀ t k, B t k ∈ sphericalHarmonic 5 2)
    (hm' : ∀ t k, T t k ∈ sphericalHarmonic 5 2)
    (he : ∀ t ∈ Icc (-1) 1, B (-t) = B t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt B ((1 - t ^ 2)⁻¹ • T t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := fun t k => selfLHRem ν (fun z => B z k) t
    36 * (∫ t, ∑ k, ‖Y t k‖ ^ 2 ∂ν) ≤ selfLHCost ν B T := by
  intro ν Y
  have hi (k : Fin 6) : Integrable (fun t => ‖Y t k‖ ^ 2) ν :=
    self_pair_integrable a ha ((self_lh_continuous ν (continuousOn_pi.mp hb k)).norm.pow 2)
  rw [integral_finsetSum _ (fun k _ => hi k), Finset.mul_sum]
  unfold selfLHCost
  refine Finset.sum_le_sum fun k _ => ?_
  apply self_lh_subspace (sphericalHarmonic 5 2) a ha (continuousOn_pi.mp hb k)
    (continuousOn_pi.mp ht k) (fun t => hm t k) (fun t => hm' t k)
    (fun t h => congrFun (he t h) k)
  intro t h
  exact hasDerivAt_pi.mp (hd t h) k

end HarmonicMap
