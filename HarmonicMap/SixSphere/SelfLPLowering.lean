module

public import HarmonicMap.SixSphere.SelfLPDiag
public import HarmonicMap.SixSphere.SelfLNDeductionBound
import Mathlib.Tactic.Linarith

/-!
# Diagonal estimates for the lowering column

III.7B.1 of `main.tex`. The two low diagonals reserve
0.015 each for the mixed entry. The high coefficient only
uses the mass of the residual of rQ.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The three diagonal comparisons on the lowering column of (FI1). -/
theorem self_lp_lowering {ν : Measure ℝ}
    {p g δ : ℝ} (c : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 8.6)
    (hd : 0 ≤ δ) (h₀ : 0.0099 ≤ selfLKZero ν ^ 2) (h₂ : 0.5634 ≤ selfLKTwo ν ^ 2) :
    let d := (1.52 + c) * (g + δ)
    let k := 0.52 * g + δ
    let b := 6.1136 - 0.8
    let C := selfLLCY p g d 0.8
    let L := selfLLLY p g 0.8
    selfLPA 38.8 9.9 p g δ c + 0.015 ≤ selfLKA ν C L k 0.8 ∧
      selfLPE 83 21.6 p g δ c + 0.015 ≤ selfLKReduced ν C L k 0.8 b ∧
      selfLPD 63 23.7 p g δ c ≤ selfLKD ν C L k 0.8 b := by
  intro d k b C L
  have hl : L ≤ 14.3248 := by unfold L selfLLLY; linarith only [hp', hg']
  have hi : -19.692 ≤ L := by unfold L selfLLLY; linarith only [hp, hg]
  have hG := (self_ln_deduction_bound hl).1 hi
  obtain ⟨hM, hT, hU⟩ := self_lp_diag
  dsimp only [selfLPA, selfLPE, selfLPD, selfLKA, selfLKReduced, selfLKE, selfLKD,
    selfLKRest, C, k, b, d, selfLLCY]
  rw [hM, hT, hU]
  unfold L selfLLLY at hG ⊢
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hp, hg, hd, h₀]
  · linarith only [hp, hg, hd, h₂, hG]
  · linarith only [hp, hg, hd, h₀, h₂]

end HarmonicMap
