module

public import HarmonicMap.Defs.SelfLG
public import HarmonicMap.Defs.SelfLY
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The affine estimates at small radius in (FI6)

III.7C.1 of `main.tex`. On this interval the cubic terms in the
symmetric potentials are bounded using the upper bound on squared radius.
-/

public section

namespace HarmonicMap

/-- The three upper lines and the lower line for the radial contribution in (FI6). -/
theorem self_mi_lines {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.65) :
    let s := r ^ 2
    let x := 1 - s
    selfLGSym x ≤ 440 - 779 * s ∧
    selfLYLower x ≤ 442.65 + 486 * s ∧
    selfLYUpper x ≤ 936 - 1258 * s ∧
    32.4 * s ≤ 37.27 * s + 2.72 * s * x - 9.887 * r ^ 3 := by
  intro s x
  have hs : 0 ≤ s := sq_nonneg r
  have hs' : s ≤ 0.4225 := by
    unfold s
    nlinarith only [hr, hr']
  have h₂ := mul_le_mul_of_nonneg_left hs' hs
  have h₃ := mul_le_mul_of_nonneg_left hs' (sq_nonneg s)
  unfold selfLGSym selfLYLower selfLYUpper x
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hs, h₂, h₃]
  · linarith only [sq_nonneg s]
  · linarith only [hs, h₂, h₃]
  · rw [pow_succ r 2]
    linarith only [hs, h₂, mul_le_mul_of_nonneg_left hr' hs]

end HarmonicMap
