module

public import HarmonicMap.Defs.SelfET
public import HarmonicMap.Defs.SelfLG
public import HarmonicMap.Defs.SelfLY

/-!
# Three potential bounds for the centered profiles

III.7C.1 of `main.tex`. Use x for squared height and r
for the complementary radius. The three fractions include g/4.
-/

@[expose] public section

namespace HarmonicMap

/-- The variable part of the trace potential in (FI7). -/
noncomputable def selfMIH (y R ν ξ x : ℝ) : ℝ :=
  let F := 3.03 * x + 0.40 * x ^ 2 + 1.43 * x ^ 3 + 1.05 * x ^ 4 + 0.78 * x ^ 5
  let G := 3.5 * x / (1 - 0.75 * x)
  F + G * R + 0.684 * (1 - y) * (1 - x) -
    ν * (1065 - 1560 * (x - 0.62) ^ 2) - 2 * ξ * selfLYTrace x

/-- The smaller of the three expressions for the symmetric part in (FI6). -/
noncomputable def selfMIMin (p ν ξ ζ : ℝ) : ℝ :=
  let q := max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2)
  let H₁ := 15.25 - q - 702 * ν - 778 * ξ - 481 * ζ
  let H₂ := 11.94 - 0.71 * q - 339 * ν - 1104 * ξ - 408 * ζ
  let H₃ := 17.67 - 1320 * ν - 886 * ξ - 936 * ζ -
    (29.795 + q) ^ 2 / (4 * (32.4 + 2337 * ν - 972 * ξ + 1258 * ζ))
  min (min H₁ H₂) H₃

/-- The trace potential after both inverse costs and the shift. -/
noncomputable def selfMITrace (p l R u g ν ξ Y r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  selfETTrace p l R r - u - 1.5 * ν * selfLGTrace x - 2 * ξ * selfLYTrace x - 44.5 * g * Y

/-- The symmetric potential with charges from both angular columns. -/
noncomputable def selfMISym (p β u g ν ξ ζ Y Z r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  selfETSym p β r - u - 3 * ν * selfLGSym x - 2 * ξ * selfLYLower x - ζ * selfLYUpper x -
    g * (17 * Y + 24 * Z)

/-- The skew potential with the larger of the two mean corrections. -/
noncomputable def selfMISkew (p u g ν ζ N r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  selfETSkew p r - u - 1.25 * ν * selfLGSkew x - (10 / 7) * ζ * selfLYSkew x - (460 / 7) * g * N

end HarmonicMap
