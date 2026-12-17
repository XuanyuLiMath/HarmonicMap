module

public import HarmonicMap.FiveSphere.BoxCheck.Basic

/-!
# The finite box check, file 3 of 4

Each theorem is one subtree of the subdivision of `main.tex` lines 799–822, evaluated by the
kernel (`decide +kernel`, natural-number arithmetic only; no `native_decide`).
-/

@[expose] public section

namespace HarmonicMap

/-- A piece of the subdivision; rejected boxes: 24. -/
theorem clear_part5 :
    FiveBox.clear 19 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 52. -/
theorem clear_part7 :
    FiveBox.clear 20 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 39. -/
theorem clear_part14 :
    FiveBox.clear 17 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 67. -/
theorem clear_part16 :
    FiveBox.clear 17 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 6. -/
theorem clear_part17 :
    FiveBox.clear 17 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 42. -/
theorem clear_part20 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.lo.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 2. -/
theorem clear_part29 :
    FiveBox.clear 17 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 12. -/
theorem clear_part30 :
    FiveBox.clear 20 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part31 :
    FiveBox.clear 16 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 61. -/
theorem clear_part32 :
    FiveBox.clear 15 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.lo.lo.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 43. -/
theorem clear_part34 :
    FiveBox.clear 17 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 48. -/
theorem clear_part43 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.hi.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part45 :
    FiveBox.clear 17 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 2. -/
theorem clear_part50 :
    FiveBox.clear 20 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 29. -/
theorem clear_part51 :
    FiveBox.clear 23 FiveBox.root.lo.lo.lo.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part59 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 58. -/
theorem clear_part63 :
    FiveBox.clear 15 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 53. -/
theorem clear_part66 :
    FiveBox.clear 13 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.hi.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 67. -/
theorem clear_part71 :
    FiveBox.clear 15 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.hi.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 27. -/
theorem clear_part72 :
    FiveBox.clear 16 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.hi.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part80 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part84 :
    FiveBox.clear 14 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part85 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.hi.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part88 :
    FiveBox.clear 14 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part90 :
    FiveBox.clear 17 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part93 :
    FiveBox.clear 14 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 18. -/
theorem clear_part103 :
    FiveBox.clear 26 FiveBox.root.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 58. -/
theorem clear_part105 :
    FiveBox.clear 24 FiveBox.root.lo.hi.lo.hi.lo.lo = true := by
  decide +kernel

end HarmonicMap
