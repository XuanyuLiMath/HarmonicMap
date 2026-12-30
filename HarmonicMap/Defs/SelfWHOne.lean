module

public import HarmonicMap.Defs.SelfWR

/-!
# Angular degree one in the odd round degrees

III.4F.1, (WH4) of `main.tex`. The index is the round degree.
The coupling is the negative of the off-diagonal matrix entry
between degrees j and j + 2.
-/

@[expose] public section

namespace HarmonicMap

/-- Square of the upward height coefficient at angular degree one. -/
noncomputable def selfWHOneStepSq (j : ℕ) : ℝ :=
  (j : ℝ) * (j + 6) / ((2 * (j : ℝ) + 5) * (2 * (j : ℝ) + 7))

/-- Upper coefficient of multiplication by height. -/
noncomputable def selfWHOneStep (j : ℕ) : ℝ := Real.sqrt (selfWHOneStepSq j)

/-- The diagonal entry of the lower comparison in (WH4). -/
noncomputable def selfWHOneDiagonal (j : ℕ) : ℝ :=
  let M := selfWHOneStepSq (j - 1) + selfWHOneStepSq j
  7.0376 * (selfWRLambda j - 1 - (selfWRLambda j - 7) * M) +
    0.6763 * selfWRLambda j - 58.24 + 8.25 * M

/-- Magnitude of the step-two coupling for j at least three. -/
noncomputable def selfWHOneCoupling (j : ℕ) : ℝ :=
  (7.0376 * (j : ℝ) * (j + 7) - 8.25) * selfWHOneStep j * selfWHOneStep (j + 1)

/-- Lower bounds for the successive pivots on odd degrees starting at three. -/
noncomputable def selfWHOnePivot (j : ℕ) : ℝ :=
  if j = 3 then 0.8 else if j = 5 then 80 else if j = 7 then 179 else
    if j = 9 then 269 else if j = 11 then 416 else 2.4 * selfWRLambda j

end HarmonicMap
