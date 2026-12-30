module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two-to-three interaction

III.5D.2 and III.5G.2 of `main.tex`. The flag even refers to radial
parity. Order four represents the tangential complement. For the b
direction use the two exceptional estimates of (5D.3) where indicated.
-/

@[expose] public section

namespace HarmonicMap

/-- Squared bound from the six signed entries of (5D.1) and (5D.2).
At even parity the last row and column are scaled as in §5G.2. -/
noncomputable def selfOCBlock (even first : Bool) (p : ℕ) (u m h : ℝ) : ℝ :=
  let n := (p : ℝ) * (p + 3 : ℝ)
  let a := (0.21 - 0.0075 * n) * (u - h) ^ 2
  let b := n / 720 * (u - 4 * m + 3 * h) ^ 2
  let c := if p = 0 then 0 else (18 - n) / 72 * (u - m) ^ 2
  let d := (if even then 2 / 3 else 1) * ((18 - n) / 7200 * (u + 20 * m + 9 * h) ^ 2)
  let e := (if even then 2 / 3 else 1) * (n / 720 * (u + 5 * m + 6 * h) ^ 2)
  let f := (if even then 4 / 3 else 1) * ((0.1875 - 0.01875 * n) * (u + h) ^ 2)
  if p = 3 then a + b + c
  else if 3 < p then 0.225 * (u - m) ^ 2
  else if first && !even && p == 0 then max (a + 3 * d / 2) (3 * f)
  else if first && p == 1 then max (a + 11 * b + 2 * d) (max (1.1 * c + 6 * e) (3 * f))
  else a + b + c + d + e + f

/-- The first direction at degree two, before multiplication by the squared norm of b. -/
noncomputable def selfOCBlockB (even : Bool) (p : ℕ) (r : ℝ) : ℝ :=
  let s := r ^ 2
  let u := 289.7275 - 194.686975 * s - 247.43935 * s ^ 2 + 0.406725 * s ^ 3
  let m := 51.8925 * r - 4.7175 * r ^ 3
  let h := if even then (-28.5) + 167.5 * s - 54 * s ^ 2 else (-104.5) + 305.5 * s - 90 * s ^ 2
  selfOCBlock even true p u m h

/-- The second direction at degree two, before multiplication by the squared norm of v. -/
noncomputable def selfOCBlockV (even : Bool) (p : ℕ) (r : ℝ) : ℝ :=
  let s := r ^ 2
  let u := 102.4 - 100.71625 * s - 83.72075 * s ^ 2 - 0.2805 * s ^ 3
  let m := (-298.03125) * r + 27.09375 * r ^ 3
  let h := if even then (-24) + 112 * s else (-88) + 208 * s
  selfOCBlock even false p u m h

end HarmonicMap
