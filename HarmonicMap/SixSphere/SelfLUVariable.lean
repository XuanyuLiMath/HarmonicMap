module

public import HarmonicMap.SixSphere.SelfLUCost
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The inverse charge before the radial estimates

III.6B.3 of `main.tex`. The constant mode is the mean of
the whole angular field. All three angular coordinates
retain their own (FI2) parameters.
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- Rewrite the varying cost as the sum of the two instances needed for (EV7). -/
theorem self_lu_variable (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → 𝓢}
    (hf : ContinuousOn f (Icc (-1) 1)) (p g δ c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := (selfLQY p g δ c)⁻¹
    let z := (selfLQZ p g δ c)⁻¹
    let Y := selfLQMuY p g δ c
    let Z := selfLQMuZ p g δ c
    selfLTVariable ν p g δ c f =
      (∫ t, selfLUCost y z (f t) ∂ν) + selfLUCost Y Z (∫ t, f t ∂ν) := by
  intro ν y z Y Z
  have hi := self_xo_integrable a ha hf.snd.snd
  have h₀ (t : ℝ) : selfZonal 0 t = 1 := by rw [selfZonal]
  have he (i : Fin 6) : (∫ t, (f t).2.2 ∂ν) i = ∫ t, (f t).2.2 i ∂ν :=
    ((ContinuousLinearMap.proj i : 𝓑 →L[ℝ] 𝓛).integral_comp_comm hi).symm
  have hc := (self_lu_cost a ha hf y z).2
  have ht : (∫ t, f t ∂ν) =
      ((∫ t, (f t).1 ∂ν), (∫ t, (f t).2.1 ∂ν), ∫ t, (f t).2.2 ∂ν) := by
    rw [← integral_pair (self_xo_integrable a ha hf.snd.fst) hi,
      ← integral_pair (self_xo_integrable a ha hf.fst) (self_xo_integrable a ha hf.snd)]
  rw [hc, ht]
  simp only [selfLUCost, he, selfLTVariable, selfLRVariable, selfLLCoeff, h₀, one_smul,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold y z Y Z selfLQMuY selfLQMuZ
  ring

end HarmonicMap
