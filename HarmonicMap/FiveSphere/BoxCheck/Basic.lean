module

public import HarmonicMap.Defs.FiveSphereBox

/-!
# Splitting the finite box check into pieces

The subdivision of `main.tex` lines 799–822 is evaluated by the kernel piece by piece; a piece is
the subtree below a box reached by a sequence of bisections.
-/

@[expose] public section

namespace HarmonicMap

/-- The lower half of a box. -/
abbrev FiveBox.lo (X : FiveBox) : FiveBox := X.halves.1

/-- The upper half of a box. -/
abbrev FiveBox.hi (X : FiveBox) : FiveBox := X.halves.2

/-- If both halves are cleared, so is the box. -/
theorem clear_of_halves {n : ℕ} {X : FiveBox} (h1 : FiveBox.clear n X.lo = true)
    (h2 : FiveBox.clear n X.hi = true) : FiveBox.clear (n + 1) X = true := by
  rw [FiveBox.clear, h1, h2, Bool.and_self, Bool.or_true]

end HarmonicMap
