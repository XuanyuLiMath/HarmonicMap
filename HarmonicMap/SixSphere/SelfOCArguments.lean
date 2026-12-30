module

public import HarmonicMap.Defs.SelfOCBlock
public import HarmonicMap.Defs.SelfWJ
import Mathlib.Tactic.Ring

/-!
# Coefficients of the two-to-three matrix

III.5D.2 and III.5G.2 of `main.tex`. The derivative shift affects only
the third argument of the scalar block.
-/

public section

namespace HarmonicMap

/-- The first two polynomial arguments are the coefficients of J + M and M. -/
theorem self_oc_arguments (even : Bool) (p : ℕ) (r : ℝ) :
    let mB := 51.8925 * r - 4.7175 * r ^ 3
    let mV := (-298.03125) * r + 27.09375 * r ^ 3
    let hB := if even then (-28.5) + 167.5 * r ^ 2 - 54 * (r ^ 2) ^ 2
      else (-104.5) + 305.5 * r ^ 2 - 90 * (r ^ 2) ^ 2
    let hV := if even then (-24) + 112 * r ^ 2 else (-88) + 208 * r ^ 2
    selfOCBlockB even p r = selfOCBlock even true p (selfWJCoeffB r + mB) mB hB ∧
      selfOCBlockV even p r = selfOCBlock even false p (selfWJCoeffV r + mV) mV hV := by
  dsimp only [selfOCBlockB, selfOCBlockV, selfWJCoeffB, selfWJCoeffV, selfWJD]
  constructor <;> congr 1 <;> ring

end HarmonicMap
