module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.Defs.SelfWRWeight

/-!
# Weak odd coupling coefficients

III.4B.4–6, `main.tex` lines 14309–14548. As in (WR6), Y is
ten times the shifted mean and x is the squared height.
-/

@[expose] public section

namespace HarmonicMap

/-- The coefficient of the weak cubic term of (AE). -/
noncomputable def selfWRFourB (b Y x : ℝ) : ℝ :=
  let h := 0.69 * b - 3.5 * (Y / 10)
  let K := 0.45 * b + 1.5 * (Y / 10)
  62.5 * (h + (x - 1 / 7) * K) + 20 * (1 - x) * K

/-- The weak moment in the displacement identity. -/
noncomputable def selfWRFourMoment (b Y : ℝ) : ℝ :=
  b + 95 * (Y / 10 - 0.2 * b)

/-- The shifted rotation coefficient in (4B.2). -/
noncomputable def selfWRFourC (b Y x : ℝ) : ℝ :=
  selfWRFourB b Y x + selfWRFourMoment b Y

/-- The difference between the two low source terms in (4B.2). -/
noncomputable def selfWRFourM (b Y x : ℝ) : ℝ :=
  selfWRU x * selfWRSixF b Y x - selfWRSixA b Y x

/-- The coefficient of the odd weak remainder in (4B.3). -/
noncomputable def selfWRFourG (b Y x : ℝ) : ℝ :=
  selfWRFourC b Y x * selfWRSixF b Y x - selfWRSixD b Y x

end HarmonicMap
