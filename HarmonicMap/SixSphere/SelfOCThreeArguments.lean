module

public import HarmonicMap.Defs.SelfOCThree
public import HarmonicMap.Defs.SelfWJ
import Mathlib.Tactic.Ring

/-!
# Coefficients of the one-to-two matrix

III.5E.1 of `main.tex`. The derivative shift affects only
the third argument of the scalar block.
-/

public section

namespace HarmonicMap

/-- The first two polynomial arguments are the coefficients of J + M and M. -/
theorem self_oc_three_arguments (p : ℕ) (r : ℝ) :
    let mB := 51.8925 * r - 4.7175 * r ^ 3
    let mV := (-298.03125) * r + 27.09375 * r ^ 3
    let hB := (-76) + 246 * r ^ 2 - 75 * (r ^ 2) ^ 2
    let hV := (-64) + 168 * r ^ 2
    selfOCThreeB p r = selfOCThreeBlock p r (selfWJCoeffB r + mB) mB hB ∧
      selfOCThreeV p r = selfOCThreeBlock p r (selfWJCoeffV r + mV) mV hV := by
  dsimp only [selfOCThreeB, selfOCThreeV, selfWJCoeffB, selfWJCoeffV, selfWJD]
  constructor <;> congr 1 <;> ring

end HarmonicMap
