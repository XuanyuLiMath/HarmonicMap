module

public import HarmonicMap.SixSphere.SelfLPHigh
public import HarmonicMap.SixSphere.SelfLPColumn
public import HarmonicMap.SixSphere.SelfLPLowering
public import HarmonicMap.SixSphere.SelfLPRaising
public import HarmonicMap.SixSphere.SelfLPTangential
public import HarmonicMap.SixSphere.SelfLNRound
public import HarmonicMap.SixSphere.SelfLNMixed
import Mathlib.Tactic.NormNum

/-!
# The three smaller radial forms in (FI1)

III.7B.1 of `main.tex`. Use the exact two moments of rQ at
the chosen height. All three columns use the same estimates
for these moments and the same allowance for rounding.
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

/-- The full table (FI1) gives a lower bound for (EV5) with τ equal to 0.8. -/
theorem self_lp_table (a : 𝔼) (ha : ‖a‖ = 1) {B : ℝ → 𝓑}
    (hb : ContinuousOn B (Icc (-1) 1)) (hm : ∀ t i, B t i ∈ sphericalHarmonic 5 2)
    {p g δ : ℝ} (c : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 8.6)
    (hd : 0 ≤ δ) (hd' : δ ≤ 0.30) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfLPBound ν p g δ c B ≤ selfLMBound ν p g δ c 0.8 B := by
  intro ν
  obtain ⟨hy, hz, hn⟩ := self_lp_high a ha hb hm
  obtain ⟨h₀, h₂, h₁, h₃⟩ := self_ln_round a ha
  obtain ⟨py, pz, pn⟩ := self_ln_mixed hp (hp'.trans (by norm_num)) hg hg' hd hd' h₁ h₃
  have y := self_lp_lowering c hp hp' hg hg' hd h₀ h₂
  have z := self_lp_raising c hp hp' hg hg' hd h₀ h₂
  have n := self_lp_tangential c hp hp' hg hg' hd h₀ h₂
  dsimp only [selfLPBound, selfLMBound]
  refine add_le_add (add_le_add ?_ ?_) (Finset.sum_le_sum fun i _ => ?_)
  · exact self_lp_column ν _ hy y py
  · exact self_lp_column ν _ hz z pz
  · exact self_lp_column ν _ (hn i) n pn

end HarmonicMap
