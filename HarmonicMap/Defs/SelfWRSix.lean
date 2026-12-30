module

public import Mathlib.Basic.Real.Basic

/-!
# Polynomial data for the even weak rotation

III.4B.1–3, (AE), (WR5) and (WR6) of `main.tex`. The second
variable is Y = 10v and the last argument x is the squared height.
-/

@[expose] public section

namespace HarmonicMap

/-- Weak moment budget. -/
noncomputable def selfWRSixR (b Y : ℝ) : ℝ :=
  (0.15 * b ^ 2 + 6.5 * (Y / 10 - 0.2 * b) ^ 2) / 0.03857

/-- Weight in the trace pairing. -/
noncomputable def selfWRSixW (x : ℝ) : ℝ := 1 - x + 0.25 * x

/-- Constant and second harmonic of the even weak average. -/
noncomputable def selfWRSixF (b Y x : ℝ) : ℝ :=
  Y / 10 - 0.2 * b + 21 / 8 * (x - 1 / 7) * b

/-- Mixed coefficient of the rotation in (AE). -/
noncomputable def selfWRSixA (b Y x : ℝ) : ℝ :=
  let h := 0.69 * b - 3.5 * (Y / 10)
  let K := 0.45 * b + 1.5 * (Y / 10)
  let k := 1 + 0.10 * x
  let L := (21.25 * x - 31.25 / 7) * k + 20 * 0.10 * x * (1 - x)
  let N := (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * (1 - x)
  31.25 * k * h + (L + 10 * N) * K

/-- Quadratic cost of the rotation in (AE). -/
noncomputable def selfWRSixD (b Y x : ℝ) : ℝ :=
  let h := 0.69 * b - 3.5 * (Y / 10)
  let K := 0.45 * b + 1.5 * (Y / 10)
  31.25 * (h + (x - 1 / 7) * K) ^ 2 + 20 * x * (1 - x) * K ^ 2

/-- Quadratic multiplier of the high even remainder. -/
noncomputable def selfWRSixL (b Y x : ℝ) : ℝ :=
  selfWRSixD b Y x + selfWRSixW x * selfWRSixA b Y x ^ 2 / (14 * selfWRSixR b Y)

/-- Linear multiplier of the high even remainder for a given weighted mean. -/
noncomputable def selfWRSixK (b Y c x : ℝ) : ℝ :=
  selfWRSixL b Y x * selfWRSixF b Y x -
    selfWRSixW x * selfWRSixA b Y x * c / (14 * selfWRSixR b Y)

/-- Polynomial interpolation of the numerator of the linear multiplier.
The argument C is the integral of WAF before dividing by the mean of W. -/
noncomputable def selfWRSixB (b Y C t x : ℝ) : ℝ :=
  (t * selfWRSixD b Y x + selfWRSixW x * selfWRSixA b Y x ^ 2 / 14) * selfWRSixF b Y x -
    0.08 * selfWRSixW x * selfWRSixA b Y x * C

end HarmonicMap
