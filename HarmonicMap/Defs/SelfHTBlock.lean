module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# Squared bounds for the degree-three blocks

III.5B.3 of `main.tex`. The transverse degrees are 0 through 4.
Index 5 denotes the tangential complement. The flag is true on O.
-/

@[expose] public section

namespace HarmonicMap

/-- Frobenius bound in (HT5) after scaling the lowering column by √1.6.
Use the separate estimate of (TM) on the tangential complement. -/
noncomputable def selfHTBlock (p : ℕ) (u m h : ℝ) : ℝ :=
  let y := (p : ℝ) * (p + 3 : ℝ)
  if p ≤ 3 then
    (2 / 9 - y / 180) * (u - h) ^ 2 + y / 1680 * (u - 5 * m + 4 * h) ^ 2 +
      (if p = 0 then 0 else (28 - y) / 112 * (u - m) ^ 2) +
      (28 - y) / 25200 * (u + 30 * m + 11 * h) ^ 2 +
      y / 1680 * (u + 6 * m + 7 * h) ^ 2 + 7 * (18 - y) / 375 * (u + h) ^ 2
  else if p = 4 then (u - h) ^ 2 / 15 + (u - 5 * m + 4 * h) ^ 2 / 60
  else 7 / 30 * (u - m) ^ 2

/-- Squared bound in the first direction before dividing by 12. -/
noncomputable def selfHTBlockB (odd : Bool) (p : ℕ) (r : ℝ) : ℝ :=
  let s := r ^ 2
  let k := 1 + 0.10 * (1 - s)
  let u := 289.7275 - 194.686975 * s - 247.43935 * s ^ 2 + 0.406725 * s ^ 3
  let m := 47.175 * r * k
  let h := if odd then (-9.5) + 164.5 * s - 54 * s ^ 2 else 28.5 + 152.5 * s - 54 * s ^ 2
  selfHTBlock p u m h

/-- Squared bound in the second direction before dividing by 160. -/
noncomputable def selfHTBlockV (odd : Bool) (p : ℕ) (r : ℝ) : ℝ :=
  let s := r ^ 2
  let k := 1 + 0.10 * (1 - s)
  let u := 102.4 - 100.71625 * s - 83.72075 * s ^ 2 - 0.2805 * s ^ 3
  let m := (-270.9375) * r * k
  let h := if odd then (-8) + 112 * s else 24 + 112 * s
  selfHTBlock p u m h

/-- The degree-twelve polynomial with the largest Bernstein coefficient
of the six first-direction bounds, rounded up at each index. -/
noncomputable def selfHTCeiling (odd : Bool) (r : ℝ) : ℝ :=
  if odd then
    4727 - 492 * r - 5478 * r ^ 2 + 660 * r ^ 3 - 4455 * r ^ 4 - 792 * r ^ 5 +
      4620 * r ^ 6 + 5940 * r ^ 8 + 20240 * r ^ 9 - 49764 * r ^ 10 + 35724 * r ^ 11 -
      8511 * r ^ 12
  else
    4951 - 372 * r - 4950 * r ^ 2 + 660 * r ^ 3 - 4455 * r ^ 4 - 5544 * r ^ 5 +
      20328 * r ^ 6 - 29304 * r ^ 7 + 45540 * r ^ 8 - 26180 * r ^ 9 - 3828 * r ^ 10 +
      7020 * r ^ 11 - 1075 * r ^ 12

end HarmonicMap
