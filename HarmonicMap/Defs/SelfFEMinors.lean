module

public import HarmonicMap.Defs.SelfFE

/-!
# Principal minors in the even average

III.5C.2 of `main.tex`. Use the order β b, f₄, γ f₆ in the matrix.
-/

@[expose] public section

namespace HarmonicMap

/-- Lower bounds on the three trailing minors in (FE2). -/
def selfFEMinors (d G L : ℝ) : Prop :=
  let C := (16622 / 9625 - 0.011 - L) / (14 / 1573) + 1.14 * 3 ^ 2
  let D := 1.25 + 22.83 * (56 / 143) + 36 * d - 4.4 + 187.93 * (2 / 13) + 1.14 * (40 / 11) ^ 2
  let E := (187.93 * (6 / 17) + 66 * d - 4.4 + G) / (12 / 221) + 1.14 * (22 / 3) ^ 2
  let a := (-60.1948 : ℝ)
  let b := (25.08 : ℝ)
  let c := (-218.33 : ℝ)
  1100 < E ∧ 9600 < D * E - c ^ 2 ∧
    10 ^ 5 < C * D * E + 2 * a * b * c - C * c ^ 2 - D * b ^ 2 - E * a ^ 2

end HarmonicMap
