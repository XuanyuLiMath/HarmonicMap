module

public import HarmonicMap.SixSphere.SelfZonalRow
public import HarmonicMap.Defs.SelfLP
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The derivative entry in the radial table

III.7B.1 of `main.tex`. The two derivative entries are
rational after squaring the mixed coefficient. This fixes
the constant term before the deduction in (FI1).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The exact entries from (FE1) used for the second diagonal. -/
theorem self_lp_diag :
    selfZonalM 2 = 31 / 77 ∧ selfZonalT 2 = 112 / 11 ∧
      selfZonalU 2 ^ 2 = 324 * (224 / 4719) := by
  obtain ⟨hm, ht, -, hu, -⟩ := self_zonal_table
  refine ⟨hm, ht, ?_⟩
  rw [← hu, selfZonalU, show (2 : ℕ) + 1 = 3 by rfl]
  push_cast
  ring

end HarmonicMap
