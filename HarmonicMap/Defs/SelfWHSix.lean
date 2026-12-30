module

public import HarmonicMap.Defs.SelfWJ

/-!
# Low moment sources in the weak first angular mode

III.4F.2 of `main.tex`, (WH6). All six scalar coefficients are
functions of the radius. The common factor αz in the even source
is kept outside the two even coefficients.
-/

@[expose] public section

namespace HarmonicMap

/-- The coefficient of the strong quadratic moment in the even source. -/
noncomputable def selfWHSixEB (r : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  let W := -2 * 2.25 * 0.68 * 0.10 / (4 + 0.10)
  let L := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
  selfWJCoeffB r - 12 * r * W * (2.625 * x - 0.575) + (62.5 - (7 + 14 * L) * r) * 0.74

/-- The coefficient of the shifted strong mean in the even source. -/
noncomputable def selfWHSixEV (r : ℝ) : ℝ :=
  let W := -2 * 2.25 * 0.68 * 0.10 / (4 + 0.10)
  let L := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
  selfWJCoeffV r - 12 * r * W - (62.5 - (7 + 14 * L) * r) * 4.25

/-- The part multiplying j in the odd source, for weak coefficients h and K. -/
noncomputable def selfWHSixL (r h K : ℝ) : ℝ :=
  let x := 1 - r ^ 2
  (-62.5) * (h + (x - 1 / 7) * K) + r * (75 * h + 2 * (18.5 / 7 - 38.5 * x) * K)

/-- Coefficient of the two quadratic moments. -/
noncomputable def selfWHSixOBB (r : ℝ) : ℝ :=
  let N := (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * r ^ 2
  let t := 2.625 * (1 - r ^ 2) - 0.575
  selfWJCoeffB r * t - 21.6 * r * N * t + 0.74 * selfWHSixL r 0.69 0.45

/-- Coefficient of the strong quadratic moment and the shifted weak mean. -/
noncomputable def selfWHSixOBV (r : ℝ) : ℝ :=
  let N := (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * r ^ 2
  let t := 2.625 * (1 - r ^ 2) - 0.575
  selfWJCoeffB r - 72 * r * N * t + 0.74 * selfWHSixL r (-3.5) 1.5

/-- Coefficient of the shifted strong mean and the weak quadratic moment. -/
noncomputable def selfWHSixOVB (r : ℝ) : ℝ :=
  let N := (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * r ^ 2
  let t := 2.625 * (1 - r ^ 2) - 0.575
  selfWJCoeffV r * t - 21.6 * r * N - 4.25 * selfWHSixL r 0.69 0.45

/-- Coefficient of the two shifted means. -/
noncomputable def selfWHSixOVV (r : ℝ) : ℝ :=
  let N := (5 - 2.25 * 0.68 + 5 * 0.10) / 3 - 0.10 * r ^ 2
  selfWJCoeffV r - 72 * r * N - 4.25 * selfWHSixL r (-3.5) 1.5

end HarmonicMap
