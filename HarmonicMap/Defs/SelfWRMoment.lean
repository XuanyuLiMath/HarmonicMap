module

public import Mathlib.Basic.Real.Basic

/-!
# Moments of nonnegative integer powers of the radius

III.4A.3, `main.tex` lines 13826–13837. The two initial
values are the total mass and the mean radius.
-/

@[expose] public section

namespace HarmonicMap

/-- The normalized recurrence for the radius moments. -/
noncomputable def selfWRMoment (M : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => M
  | j + 2 => (6 + (j : ℝ)) / (7 + (j : ℝ)) * selfWRMoment M j

end HarmonicMap
