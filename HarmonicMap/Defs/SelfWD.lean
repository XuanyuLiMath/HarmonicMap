module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# Degree-two weak diagonal coefficients

III.4E.3 of `main.tex`. The Boolean parameter is true for odd
antipodal parity. The squared radius is s and x is the squared height.
The independent parameter y represents the squared spread p².
-/

@[expose] public section

namespace HarmonicMap

/-- The initial diagonal after projecting out the common 2.35. -/
noncomputable def selfWDC (odd : Bool) (r : ℝ) : ℝ :=
  15.365 + 53.31 * r ^ 2 + 9.34 / r ^ 2 - 14 * r + (if odd then 36 else 0)

/-- The polynomial sC in which the reciprocal term is cleared before evaluation. -/
noncomputable def selfWDCleared (odd : Bool) (r : ℝ) : ℝ :=
  9.34 + r ^ 2 * (15.365 + 53.31 * r ^ 2 - 14 * r + (if odd then 36 else 0))

/-- The coefficient A of the weak moment budget. -/
noncomputable def selfWDA (odd : Bool) (r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  6.25 + r * (if odd then 70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3
    else 31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3)

/-- The coefficient L of the last-axis mass. -/
noncomputable def selfWDL (odd : Bool) (r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  x * ((if odd then 417 - 134.5 * x else 395 - 76.5 * x) * r +
    (88 + 62 * x + 286 * x ^ 2) / 8)

/-- The coefficient mr of the squared spread. -/
noncomputable def selfWDK (odd : Bool) (r : ℝ) : ℝ :=
  (if odd then 52 else 37) * r

/-- The diagonal D before the two adjacent interactions, with Z = Q²/8. -/
noncomputable def selfWDD (odd : Bool) (r R l y Z : ℝ) : ℝ :=
  selfWDC odd r - selfWDA odd r * R - selfWDL odd r * l - selfWDK odd r * y - Z

/-- The six degree-nine tests used in each parity and row of (WJ3). -/
def selfWDTest (odd : Bool) (r q t e d k : ℝ) : Prop :=
  let A := selfWDA odd r
  let L := selfWDL odd r
  let K := selfWDK odd r
  0 ≤ K - 0.414 * (A + q) ∧ 0 ≤ 1.568 * A - K ∧
    (∀ u : ℝ, u = 0 ∨ u = 0.10 →
      0 ≤ selfWDCleared odd r - r ^ 2 * (0.705 * A + 0.716 * K + e + d + u * (L - 1.63 * A))) ∧
    (∀ u : ℝ, u = 0 ∨ u = 0.10 → 0 ≤ A - 0.705 * q - k - u * (t - 1.63 * q))

end HarmonicMap
