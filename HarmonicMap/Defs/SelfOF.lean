module

public import HarmonicMap.Defs.SelfOB

/-!
# Scalar costs in the finite comparison

III.7D.4 of `main.tex`. Separate the signed trace interval
from the value of the inverse costs. The squared spread is r.
The arguments X and V are lengths and Y is their signed pairing.
-/

open Set

@[expose] public section

namespace HarmonicMap

/-- Both low trace bounds needed for the later joint estimate. The second bound on `B` keeps the
sign of `Y`, as required in (8.8). -/
def selfOFTrace (p g r X V Y Z t u J B : ℝ) : Prop :=
  let k := selfNYK 0.87 Z t
  let A := (31.1 - 2.3 * k + (5.5 + 1.1 * k) * p) / 20
  let d := 62.5 + 12.5 * k
  let e := 4.4 + 2.8 * k + (15.2 + 3.3 * k) * p
  let U := A * g + t * (0.102 - 1.59 * r + 1.117 * k) + 0.0051 * u
  B ∈ Icc 0 (1.120 * t + 0.11 * g) ∧
    B ≤ (-2.3 + 1.1 * p) * X ^ 2 - 12.5 * Y + (2.8 + 3.3 * p) * X * V + 5 * V ^ 2 + 1.120 * t ∧
    J ∈ Icc (-0.27 * g) (U - (280 * A - 26) * V ^ 2 - d * Y + e * X * V)

/-- The term T in (FS1), including both negative constants. -/
noncomputable def selfOFT (p g Z t J B : ℝ) : ℝ :=
  selfNYTraceCost Z t g J B + (0.134 * g) ^ 2 / (4 * (18.5 + 38.72 * t)) +
    selfNYPrice p g t

/-- Weight of the remaining symmetric square. -/
noncomputable def selfOFWeight (t : ℝ) : ℝ :=
  t / (4 * selfNYQ 0.885 (selfNYZ t) t)

/-- The two skew terms and the part of (FI24) beyond the cubic cost. -/
noncomputable def selfOFDebit (p g t u X V Y : ℝ) : ℝ :=
  let k := selfNYK 0.885 (selfNYZ t) t
  let w := selfOFWeight t
  let ρ := g / (24 * t)
  let s := (6.85 / 52) ^ 2 * p ^ 2
  0.012 * p ^ 2 * g * X ^ 2 + 2.7 * g * V ^ 2 + w * selfOBAxes p k ρ X V Y +
    w * s * selfOBShift k t u X V Y

/-- The fixed part of (FI12) with the additional signed gain (FR26). -/
noncomputable def selfOFGain (p g h X V Y : ℝ) : ℝ :=
  let q := min g 0.70
  (0.225 - 2.996 * p - 2.065 * p ^ 2 + q * (0.285 + 0.070 * p + 0.28 * p ^ 2)) * X ^ 2 +
    (-1.12 + 3.976 * p - 132.45 * h) * Y -
    (0.56 + 2.72 * p + 5.75 * p ^ 2) * X * V + (1.48 - 12.4 * p - 6.2 * p ^ 2) * V ^ 2 +
    ((0.267 + 1.86 * p + 4.53 * p ^ 2) * (X * V + Y) - 2.81 * p * V ^ 2)

end HarmonicMap
