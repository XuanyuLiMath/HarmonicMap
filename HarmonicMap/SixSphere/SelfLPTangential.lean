module

public import HarmonicMap.SixSphere.SelfLPDiag
public import HarmonicMap.SixSphere.SelfLNDeductionBound
import Mathlib.Tactic.Linarith

/-!
# Diagonal estimates for the tangential column

III.7B.1 of `main.tex`. The two low diagonals reserve
0.015 each for the mixed entry. The high coefficient only
uses the mass of the residual of rQ.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The three diagonal comparisons on the tangential column of (FI1). -/
theorem self_lp_tangential {ν : Measure ℝ}
    {p g δ : ℝ} (c : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 8.6)
    (hd : 0 ≤ δ) (h₀ : 0.0099 ≤ selfLKZero ν ^ 2) (h₂ : 0.5634 ≤ selfLKTwo ν ^ 2) :
    let d := (1.52 + c) * (g + δ)
    let k := 0.52 * g + δ
    let b := 6.1136 - 0.8
    let C := selfLLCA p g d 0.8 + 18.79
    let L := selfLLLA p g 0.8 - 12.67
    selfLPA 58 7.06 p g δ c + 0.015 ≤ selfLKA ν C L k 0.8 ∧
      selfLPE 90 17.99 p g δ c + 0.015 ≤ selfLKReduced ν C L k 0.8 b ∧
      selfLPD 55 18.8 p g δ c ≤ selfLKD ν C L k 0.8 b := by
  intro d k b C L
  have hl : L ≤ 14.3248 := by unfold L selfLLLA; linarith only [hp', hg']
  have hi : -51.242 ≤ L := by unfold L selfLLLA; linarith only [hp, hg]
  have hG := (self_ln_deduction_bound hl).2.2 hi
  obtain ⟨hM, hT, hU⟩ := self_lp_diag
  dsimp only [selfLPA, selfLPE, selfLPD, selfLKA, selfLKReduced, selfLKE, selfLKD,
    selfLKRest, C, k, b, d, selfLLCA]
  rw [hM, hT, hU]
  unfold L selfLLLA at hG ⊢
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hp, hg, hd, h₀]
  · linarith only [hp, hg, hd, h₂, hG]
  · linarith only [hp, hg, hd, h₀, h₂]

end HarmonicMap
