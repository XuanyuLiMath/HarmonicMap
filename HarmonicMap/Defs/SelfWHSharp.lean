module

public import Mathlib.Basic.Real.Basic

/-!
# Weak cost before the final square completion

III.4A.4 and III.4B.6 of `main.tex`. The sharp form is used when
combining (GP2) with (WR4) in (4B.4).
-/

@[expose] public section

namespace HarmonicMap

/-- The weak quadratic, before or after bounding it by the shifted mean. -/
noncomputable def selfWHCharge (sharp : Bool) (m b : ℝ) : ℝ :=
  if sharp then 18 * (m + b / 2) ^ 2 - 7.5 * m ^ 2 - 3.90 * b ^ 2
  else 29 * (m + b / 5) ^ 2

end HarmonicMap
