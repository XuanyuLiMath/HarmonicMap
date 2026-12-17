module

public import HarmonicMap.FiveSphere.BoxCheck.Basic

/-!
# The finite box check, file 1 of 4

Each theorem is one subtree of the subdivision of `main.tex` lines 799–822, evaluated by the
kernel (`decide +kernel`, natural-number arithmetic only; no `native_decide`).
-/

@[expose] public section

namespace HarmonicMap

/-- A piece of the subdivision; rejected boxes: 13. -/
theorem clear_part1 :
    FiveBox.clear 25 FiveBox.root.lo.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 10. -/
theorem clear_part2 :
    FiveBox.clear 20 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 68. -/
theorem clear_part4 :
    FiveBox.clear 18 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.lo.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 47. -/
theorem clear_part8 :
    FiveBox.clear 16 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 26. -/
theorem clear_part22 :
    FiveBox.clear 15 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 58. -/
theorem clear_part23 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 62. -/
theorem clear_part24 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 66. -/
theorem clear_part27 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.hi.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 13. -/
theorem clear_part35 :
    FiveBox.clear 18 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 52. -/
theorem clear_part37 :
    FiveBox.clear 14 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part49 :
    FiveBox.clear 17 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 44. -/
theorem clear_part53 :
    FiveBox.clear 26 FiveBox.root.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 56. -/
theorem clear_part55 :
    FiveBox.clear 13 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 42. -/
theorem clear_part56 :
    FiveBox.clear 13 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part57 :
    FiveBox.clear 14 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part60 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.lo.hi.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part62 :
    FiveBox.clear 14 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part65 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.hi.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 2. -/
theorem clear_part74 :
    FiveBox.clear 20 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part75 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part77 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part82 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 55. -/
theorem clear_part92 :
    FiveBox.clear 13 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 31. -/
theorem clear_part94 :
    FiveBox.clear 15 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 26. -/
theorem clear_part99 :
    FiveBox.clear 22 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 2. -/
theorem clear_part102 :
    FiveBox.clear 25 FiveBox.root.lo.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part107 :
    FiveBox.clear 25 FiveBox.root.lo.hi.lo.hi.hi = true := by
  decide +kernel

end HarmonicMap
