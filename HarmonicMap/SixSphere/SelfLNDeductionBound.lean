module

public import HarmonicMap.SixSphere.SelfLNDeduction
import Mathlib.Tactic.Linarith

/-!
# Three affine bounds for the deduction in (FI1)

III.7B.1 of `main.tex`. On the full range of slopes the reciprocal
term is at most 0.172. The slack at all three intercepts permits
using this uniform estimate in place of differentiating the ratio.
-/

public section

namespace HarmonicMap

/-- Upper bounds for the deduction on the lowering, raising and tangential columns. -/
theorem self_ln_deduction_bound {L : ℝ} (hl : L ≤ 14.3248) :
    let b := 6.1136 - 0.8
    let G := selfLKG L b / selfLKW L b
    (-19.692 ≤ L → G ≤ 18.22 - 0.119 * (L + 19.692)) ∧
    (-38.572 ≤ L → G ≤ 20.49 - 0.119 * (L + 38.572)) ∧
    (-51.242 ≤ L → G ≤ 22.03 - 0.119 * (L + 51.242)) := by
  intro b G
  let d : ℝ := 123.0048 - 50.16 / 13 - 109.3248
  have hw : 0 < 109.3248 - L := by linarith only [hl]
  have h : (4 / 33 * d ^ 2 + 25.08 ^ 2 * (448 / 61347)) / (109.3248 - L) ≤ 0.172 := by
    rw [div_le_iff₀ hw]
    unfold d
    linarith only [hl]
  unfold d at h
  unfold G b
  rw [self_ln_deduction L hw]
  refine ⟨fun hy => ?_, fun ha => ?_, fun hn => ?_⟩
  · linarith only [hy, h]
  · linarith only [ha, h]
  · linarith only [hn, h]

end HarmonicMap
