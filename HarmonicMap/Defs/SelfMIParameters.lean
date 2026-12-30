module

public import HarmonicMap.Defs.SelfMI
public import HarmonicMap.Defs.SelfLQ

/-!
# Parameters of the paired estimates

III.7A.1 and III.7C.1 of `main.tex`. All five inputs are fixed by
the frame. The width m is the square root of the normalized spread.
-/

@[expose] public section

namespace HarmonicMap

/-- All three inverse weights, the derivative allowances and the multiplier range. -/
def selfMIParameters (p l R g m : ℝ) : Prop :=
  let y := p ^ 2
  let δ := 0.05 + 0.19 * y
  let δ₁ := 0.08 * (R + 10 * l)
  let a := g + δ + δ₁
  let t := a / (1 - m)
  let c := max (40 * m - 6.72) 0
  let C := 28 * g + 1 + 3.60 * y + 30 * δ₁
  let ν := g / (4 * C)
  let ξ := g / (4 * selfLQY p g δ c)
  let ζ := g / (4 * selfLQZ p g δ c)
  let Y := selfLQMuY p g δ c
  let Z := selfLQMuZ p g δ c
  let N := selfLQMuN p g δ c
  0 ≤ p ∧ p < 1 ∧ 0 ≤ l ∧ l ≤ 0.10 ∧ 0 ≤ R ∧ R + 10 * l ≤ 1.734 ∧
    0 ≤ g ∧ g < 5 / 3 ∧ (0.28064 - 0.0365 * p) * p ≤ m ∧
    m ≤ (0.290 + 0.0344 * p) * p ∧ m < 0.243 ∧
    (1 + 0.28 * p + 0.04 * y) * a ≤ t ∧ t ≤ (1 + 0.43 * min p 0.75) * a ∧ t < 2.71 ∧
    0 ≤ ν ∧ 0 ≤ ξ ∧ ξ ≤ ζ ∧ ν ≤ 1 / 112 ∧
    ξ ≤ g / (244 + 60 * g) ∧ ζ ≤ g / (188 + 60 * g) ∧
    0.87 ≤ 1 - 8.30 * (1.5 * ν + 0.40 * ξ) ∧
    0.885 ≤ 1 - 8.30 * (0.60 * ν + 0.98 * ξ + 0.63 * ζ) ∧
    0.90 ≤ 1 - 8.30 * (0.15 * ν + (6 / 7) * ζ) ∧
    Y < 0.018 ∧ Z < 0.015 ∧ N < 0.018 ∧ 17 * Y + 24 * Z < 0.62

end HarmonicMap
