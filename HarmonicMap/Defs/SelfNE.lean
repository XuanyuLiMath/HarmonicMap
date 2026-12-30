module

public import HarmonicMap.Defs.SelfLI
public import HarmonicMap.Defs.SelfLCTerms

/-!
# Fixed moment inputs before the inverse

III.7B.3 of `main.tex`. The three columns on each row are
the two pure coefficients and the single mixed coefficient.
Use the radius as polynomial variable throughout.
-/

@[expose] public section

namespace HarmonicMap

/-- The trace correction before multiplication by h₀. -/
noncomputable def selfNEH (X Y V r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  let P := 2.625 * x - 0.575
  let H := -16.9921 + 1090.8455 * x + 23.780825 * x ^ 2 - 0.406725 * x ^ 3 +
    283.05 * (r * (1 + 0.1 * x))
  let K := 37.6825 + 828.99925 * x - 84.56225 * x ^ 2 + 0.2805 * x ^ 3 -
    1625.625 * (r * (1 + 0.1 * x))
  (- (H * (P * X + Y) + K * (P * Y + V))) / 6

/-- The three symmetric contractions before division by √6. -/
noncomputable def selfNES (B Z W r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  let P := 2.625 * x - 0.575
  let R := -178.9921 + 607.8455 * x - 300.219175 * x ^ 2 - 0.406725 * x ^ 3
  let T := -106.3175 + 156.99925 * x - 84.56225 * x ^ 2 + 0.2805 * x ^ 3
  R * (P * B + Z) + T * (P * Z + W)

/-- The pure scalar cost restored in (EV10). -/
noncomputable def selfNEC (X Y V r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  let P := 2.625 * x - 0.575
  14 / 5 * (P ^ 2 * X + 2 * P * Y + V) +
    (5.5 * 45 ^ 2 * 5 / 66 ^ 2) * x * (1 - 0.8 * x) ^ 2 * X

/-- The part retained for the second symmetric square in III.7D.3. -/
noncomputable def selfNEReserve (p X V Y B Z W : ℝ) : ℝ :=
  let s := 0.1203 * p
  21.64 * (B + s * X ^ 2) - 33.05 * (Z + s * Y) + 33.05 ^ 2 / (4 * 21.64) * (W + s * V ^ 2)

end HarmonicMap
