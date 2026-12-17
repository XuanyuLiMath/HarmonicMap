module

public import HarmonicMap.FiveSphere.BoxCheck.Basic

/-!
# The finite box check, file 2 of 4

Each theorem is one subtree of the subdivision of `main.tex` lines 799–822, evaluated by the
kernel (`decide +kernel`, natural-number arithmetic only; no `native_decide`).
-/

@[expose] public section

namespace HarmonicMap

/-- A piece of the subdivision; rejected boxes: 65. -/
theorem clear_part3 :
    FiveBox.clear 18 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.lo.lo.hi.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 56. -/
theorem clear_part9 :
    FiveBox.clear 16 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 43. -/
theorem clear_part12 :
    FiveBox.clear 14 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.lo.hi.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 48. -/
theorem clear_part21 :
    FiveBox.clear 13 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part28 :
    FiveBox.clear 14 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.hi.hi.lo.hi.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 68. -/
theorem clear_part36 :
    FiveBox.clear 14 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part41 :
    FiveBox.clear 14 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.lo.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 49. -/
theorem clear_part46 :
    FiveBox.clear 16 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.hi.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 30. -/
theorem clear_part48 :
    FiveBox.clear 15 FiveBox.root.lo.lo.lo.lo.hi.lo.lo.hi.hi.lo.hi.hi.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 58. -/
theorem clear_part52 :
    FiveBox.clear 24 FiveBox.root.lo.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 19. -/
theorem clear_part54 :
    FiveBox.clear 18 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part58 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part61 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.lo.lo.hi.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part68 :
    FiveBox.clear 17 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 10. -/
theorem clear_part69 :
    FiveBox.clear 18 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.hi.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 28. -/
theorem clear_part70 :
    FiveBox.clear 15 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.hi.hi.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part76 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part78 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 37. -/
theorem clear_part83 :
    FiveBox.clear 12 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 63. -/
theorem clear_part91 :
    FiveBox.clear 13 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.hi.lo.lo.lo.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 10. -/
theorem clear_part95 :
    FiveBox.clear 16 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part96 :
    FiveBox.clear 17 FiveBox.root.lo.lo.hi.lo.lo.lo.lo.lo.hi.lo.lo.hi.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 2. -/
theorem clear_part100 :
    FiveBox.clear 23 FiveBox.root.lo.lo.hi.lo.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 45. -/
theorem clear_part101 :
    FiveBox.clear 24 FiveBox.root.lo.lo.hi.lo.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 55. -/
theorem clear_part104 :
    FiveBox.clear 26 FiveBox.root.lo.hi.lo.lo = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 23. -/
theorem clear_part106 :
    FiveBox.clear 24 FiveBox.root.lo.hi.lo.hi.lo.hi = true := by
  decide +kernel

/-- A piece of the subdivision; rejected boxes: 1. -/
theorem clear_part108 :
    FiveBox.clear 27 FiveBox.root.lo.hi.hi = true := by
  decide +kernel

end HarmonicMap
