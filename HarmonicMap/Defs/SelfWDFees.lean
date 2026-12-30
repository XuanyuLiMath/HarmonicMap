module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# Degree-one costs in (WH12)

III.4E.4 of `main.tex`. At each shared endpoint choose the
row ending there. The argument x is the squared height.
-/

@[expose] public section

namespace HarmonicMap

/-- Cost on degree-one even inputs from their odd neighbors. -/
noncomputable def selfWDHO (x σ : ℝ) : ℝ :=
  if x ≤ 0.1 then 5 else if x ≤ 0.4 then 3.65 else if x ≤ 0.5 then 3.5 + 0.5 * σ
  else if x ≤ 0.7 then 3 + 1.15 * σ else if x ≤ 0.75 then 3.3 + 1.1 * σ
  else if x ≤ 0.8 then 3.85 + σ else 4.75 + σ

/-- Cost on degree-one odd inputs from their even neighbors. -/
noncomputable def selfWDHE (x : ℝ) : ℝ :=
  if x ≤ 0.1 then 12 else if x ≤ 0.5 then 9 else 8.5

end HarmonicMap
