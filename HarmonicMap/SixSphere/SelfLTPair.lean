module

public import HarmonicMap.Defs.SelfLS
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Integration of the three angular pairings

III.6B.3 of `main.tex`. Separate the lowering and raising pairings
and the six tangential coordinates in the signed height law.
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)

/-- The pairing of two continuous profiles integrates column by column. -/
theorem self_lt_pair (a : 𝔼) (ha : ‖a‖ = 1) {u x : ℝ → 𝓢}
    (hu : ContinuousOn u (Icc (-1) 1)) (hx : ContinuousOn x (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => selfLSPair (u t) (x t)) ν ∧
      (∫ t, selfLSPair (u t) (x t) ∂ν) = (∫ t, ⟪(u t).1, (x t).1⟫ ∂ν) +
        (∫ t, ⟪(u t).2.1, (x t).2.1⟫ ∂ν) + ∑ i, ∫ t, ⟪(u t).2.2 i, (x t).2.2 i⟫ ∂ν := by
  intro ν
  have hY := self_pair_integrable a ha (hu.fst.inner hx.fst)
  have hA := self_pair_integrable a ha (hu.snd.fst.inner hx.snd.fst)
  have hN (i : Fin 6) : Integrable (fun t => ⟪(u t).2.2 i, (x t).2.2 i⟫) ν :=
    self_pair_integrable a ha ((continuousOn_pi.mp hu.snd.snd i).inner
      (continuousOn_pi.mp hx.snd.snd i))
  have hS : Integrable (fun t => ∑ i, ⟪(u t).2.2 i, (x t).2.2 i⟫) ν :=
    integrable_finsetSum _ fun i _ => hN i
  refine ⟨(hY.add hA).add hS, ?_⟩
  unfold selfLSPair
  rw [integral_add (hY.fun_add hA) hS, integral_add hY hA, integral_finsetSum _ fun i _ => hN i]

end HarmonicMap
