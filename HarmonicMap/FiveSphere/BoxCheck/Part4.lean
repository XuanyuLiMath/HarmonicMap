module

public import HarmonicMap.FiveSphere.BoxCheck.Basic

/-!
# The finite box check, file 4 of 4

Each theorem is one subtree of the subdivision of `main.tex` lines 799–822, evaluated by the
kernel (`decide +kernel`, natural-number arithmetic only; no `native_decide`).
-/

@[expose] public section

namespace HarmonicMap

/-- A piece of the subdivision; rejected boxes: 19. -/
theorem clear_part6 :
    FiveBox.clear 20 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 67. -/
theorem clear_part10 :
    FiveBox.clear 16 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 55. -/
theorem clear_part11 :
    FiveBox.clear 14 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.lo.hi.hi.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 42. -/
theorem clear_part13 :
    FiveBox.clear 15 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.lo.hi.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 33. -/
theorem clear_part15 :
    FiveBox.clear 17 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 46. -/
theorem clear_part18 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 48. -/
theorem clear_part19 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 5. -/
theorem clear_part25 :
    FiveBox.clear 14 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 57. -/
theorem clear_part26 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.hi.hi.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 20. -/
theorem clear_part33 :
    FiveBox.clear 15 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 6. -/
theorem clear_part38 :
    FiveBox.clear 15 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 48. -/
theorem clear_part39 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.hi.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 58. -/
theorem clear_part40 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 35. -/
theorem clear_part42 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.hi.hi.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part44 :
    FiveBox.clear 14 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.hi.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 66. -/
theorem clear_part47 :
    FiveBox.clear 15 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.hi.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part64 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.hi.hi.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part67 :
    FiveBox.clear 14 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.hi.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part73 :
    FiveBox.clear 17 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.hi.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part79 :
    FiveBox.clear 14 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part81 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part86 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.hi.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 39. -/
theorem clear_part87 :
    FiveBox.clear 13 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 62. -/
theorem clear_part89 :
    FiveBox.clear 15 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 26. -/
theorem clear_part97 :
    FiveBox.clear 19 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part98 :
    FiveBox.clear 20 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 13. -/
theorem clear_part109 :
    FiveBox.clear 29 FiveBox.root.hi = true := by
  decide +kernel

end HarmonicMap
