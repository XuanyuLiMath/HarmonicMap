module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# Trace polynomials for the odd first mode

III.5E.3 of `main.tex`. The argument r is the radius. The
two numerator constants of the centering vector are 487
and −1155. All coefficients are rational.
-/

@[expose] public section

namespace HarmonicMap

/-- Numerator of the coefficient on b in the trace row of (OC5). -/
noncomputable def selfOHB (r : ℝ) : ℝ :=
  1097.2275 + 311.355 * r - 1327.186975 * r ^ 2 - 28.305 * r ^ 3 +
    82.56065 * r ^ 4 + 0.406725 * r ^ 6

/-- Numerator of the coefficient on v in the trace row of (OC5). -/
noncomputable def selfOHV (r : ℝ) : ℝ :=
  782.4 - 1788.1875 * r - 820.71625 * r ^ 2 + 162.5625 * r ^ 3 -
    83.72075 * r ^ 4 - 0.2805 * r ^ 6

/-- Trace potential of (OH), with the height square written in terms of r. -/
noncomputable def selfOHW (r : ℝ) : ℝ :=
  50.82 * r ^ 2 + 11.4 * r ^ 4 - 29.7947 * r - 9.8865 * r ^ 3 - 1.6 * (1 - r ^ 2)

/-- Scalar product of the two coefficient pairs, before integration by parts. -/
noncomputable def selfOHQ (r : ℝ) : ℝ :=
  -(19 - 6 * r ^ 2) * selfOHB r / 72 - selfOHV r / 63

/-- Derivative of the scalar product with respect to radius. -/
noncomputable def selfOHQ' (r : ℝ) : ℝ :=
  let b := 311.355 - 2 * 1327.186975 * r - 3 * 28.305 * r ^ 2 +
    4 * 82.56065 * r ^ 3 + 6 * 0.406725 * r ^ 5
  let v := -1788.1875 - 2 * 820.71625 * r + 3 * 162.5625 * r ^ 2 -
    4 * 83.72075 * r ^ 3 - 6 * 0.2805 * r ^ 5
  (12 * r * selfOHB r - (19 - 6 * r ^ 2) * b) / 72 - v / 63

/-- Potential on the orthogonal remainder in (OC6). -/
noncomputable def selfOHA (r : ℝ) : ℝ :=
  selfOHB r ^ 2 / 720 + selfOHV r ^ 2 / 10080 +
    ((6 - 9 * r ^ 2) * selfOHQ r + r * (1 - r ^ 2) * selfOHQ' r)

/-- Mixed coefficient after centering the two trace entries. -/
noncomputable def selfOHI (r : ℝ) : ℝ :=
  selfOHA r - (487 / 720 * (selfOHB r - 1140 + 2190 * r ^ 2 - 660 * r ^ 4) -
    1155 / 10080 * (selfOHV r - 960 + 1440 * r ^ 2))

/-- Diagonal coefficient after all three radial gaps. -/
noncomputable def selfOHJ (g q r : ℝ) : ℝ :=
  25.32 + 11.72 * r ^ 2 + selfOHW r + 13.48 * g -
    q * (421.6 - 542 * r ^ 2 + selfOHA r)

/-- Mixed coefficient after subtracting a constant by orthogonality. -/
noncomputable def selfOHR (q m r : ℝ) : ℝ :=
  selfOHW r - q * selfOHI r - m

/-- Price for completion of the square at g = 0. -/
noncomputable def selfOHZero (r : ℝ) : ℝ :=
  0.5 + (160 - 100 * r ^ 2) * (r ^ 2 - 0.65) ^ 2

/-- Price for completion of the square at g = 3. -/
noncomputable def selfOHThree (r : ℝ) : ℝ :=
  2.9 + (240 - 140 * r ^ 2) * (r ^ 2 - 0.68) ^ 2

end HarmonicMap
