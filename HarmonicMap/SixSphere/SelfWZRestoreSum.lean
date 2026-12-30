module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Restoring the signed angular products

III.4G.4 of `main.tex`. Use (AW2) and the adjacent identity before
cancelling the signed part of (4C.5).
-/

public section

namespace HarmonicMap

/-- Substitute the signed identities in the weak comparison with signs unchanged. -/
theorem self_wz_restore_sum {E A R C S M T J H D B F P W I L Q V Y O Z X G S' : ℝ}
    (h : E + A ≤ R + C + S + M + T + J + H + D + B + F + P + W)
    (h₁ : M = I + L - Q) (h₂ : T + J = (V - Y) + (O - Z - X))
    (h₃ : G = S' + A) :
    E + G + Q ≤ R + (C + L) + I + (V - Y) + (O - Z - X) + S + S' + H + D + B + F + P + W := by
  linarith only [h, h₁, h₂, h₃]

end HarmonicMap
