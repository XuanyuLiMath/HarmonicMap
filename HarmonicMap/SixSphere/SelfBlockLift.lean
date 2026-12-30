module

public import HarmonicMap.Defs.SelfBlock
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Nonnegativity of the block mass

III.2C.3, `main.tex` lines 11400–11442. The mass of the three entries of a block in (TM) is a sum of
squares.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Each primitive block has nonnegative mass. -/
theorem self_block_mass_nonneg {E : Type*} [NormedAddCommGroup E] (x : Fin 3 → E) :
    0 ≤ selfBlockMass x := by
  unfold selfBlockMass
  positivity

end HarmonicMap
