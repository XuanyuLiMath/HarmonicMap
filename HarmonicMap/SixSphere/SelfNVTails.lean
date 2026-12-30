module

public import HarmonicMap.Defs.SelfNU
import Mathlib.Tactic.Linarith

/-!
# Matrix tail bounds in the scalar energy

III.7D.2 of `main.tex`. Express the two bounds of (FI17) in terms
of the common energy for (FI22) and (FI23).
-/

public section

namespace HarmonicMap

/-- The symmetric and skew tail estimates by completion of squares. -/
theorem self_nv_tails (X V : ℝ) :
    let g := 20 * X ^ 2 + 280 * V ^ 2
    selfNUQuad 7.7 7.9 2.2 X V ≤ 0.393 * g ∧
      selfNUQuad 2.5 5 1.2 X V ≤ 0.134 * g := by
  intro g
  unfold selfNUQuad g
  constructor
  · linarith only [sq_nonneg (0.32 * X - 7.9 * V), sq_nonneg V]
  · linarith only [sq_nonneg (0.36 * X - 5 * V), sq_nonneg V]

end HarmonicMap
