module

public import HarmonicMap.Defs.SelfNY

/-!
# The joint symmetric estimate

III.7D.3 of `main.tex`. Keep the two mixed endpoints
separate for the final comparison. The part proportional
to the fixed mean includes both the constant shift and
the signed products from the two tables.
-/

@[expose] public section

namespace HarmonicMap

/-- Lower endpoint for the shifted diagonal entry. -/
noncomputable def selfOBLower (p : ℝ) : ℝ := 0.814 * p - 0.402 * p ^ 2

/-- Upper endpoint for the shifted diagonal entry. -/
noncomputable def selfOBUpper (p : ℝ) : ℝ := 1.22 * p + 0.095 * p ^ 2

/-- Negative endpoint magnitude for the first pure coefficient. -/
noncomputable def selfOBA (p k : ℝ) : ℝ :=
  19.2 - 19.1 * k + 0.1203 * p * (17.2 + 17.4 * k)

/-- Positive endpoint for the first pure coefficient. -/
noncomputable def selfOBB (p k : ℝ) : ℝ :=
  max (-12.5 + 23.8 * k + 0.1203 * p * (17.2 + 17.4 * k)) 0

/-- Lower endpoint for half the mixed coefficient. -/
noncomputable def selfOBMinus (p k ρ : ℝ) : ℝ :=
  let l := selfOBLower p
  let A := selfOBA p k
  min (21.69 * (l - ρ * A)) (79.2 * (l - ρ * A)) - 7.44 * p * (l + 2.55 * ρ)

/-- Upper endpoint for half the mixed coefficient. -/
noncomputable def selfOBPlus (p k ρ : ℝ) : ℝ :=
  let r := selfOBUpper p
  79.2 * (r + ρ * selfOBB p k) + 7.44 * p * (r + 2.55 * ρ)

/-- The coefficient of the first squared input. -/
noncomputable def selfOBX (p k ρ : ℝ) : ℝ :=
  let A := selfOBA p k
  let B := selfOBB p k
  max (A * (ρ * A - 2 * selfOBLower p)) (B * (ρ * B + 2 * selfOBUpper p)) +
    3.96 * ρ * p ^ 2

/-- The coefficient of the second squared input. -/
noncomputable def selfOBV (p ρ : ℝ) : ℝ := 6364 * ρ + 71.2 * selfOBUpper p

/-- The scalar part of the product terms in the direction of the fixed mean. -/
noncomputable def selfOBWeight (k X V Y : ℝ) (w z : ℝ × ℝ × ℝ) : ℝ :=
  (w.1 + k * z.1) * X ^ 2 + (w.2.1 + k * z.2.1) * Y + (w.2.2 + k * z.2.2) * V ^ 2

/-- Total coefficient in the direction of the fixed mean after division by t. -/
noncomputable def selfOBPhi (k t u W : ℝ) : ℝ :=
  37.6 * k * selfMPFive - 2 * (u / t) * (selfNYThree + k * selfMPFive) + W / t

/-- Price per unit of squared mean for shifting the cubic matrix. -/
noncomputable def selfOBShift (k t u X V Y : ℝ) : ℝ :=
  let m := max ((0.2062 + 0.0594 * k) * u - 1.114 * k * t) 0
  let L := max (6.5 * k - 3) 0 * X ^ 2 + 39.3 * max Y 0 + 28.3 * V ^ 2
  25.5 * m + 26.6 * L

/-- The sum over axes before multiplication by the inverse weight. -/
noncomputable def selfOBAxes (p k ρ X V Y : ℝ) : ℝ :=
  let F := selfOBPlus p k ρ
  let G := selfOBMinus p k ρ
  selfOBX p k ρ * X ^ 2 + selfOBV p ρ * V ^ 2 + (F + G) * Y + (F - G) * X * V

end HarmonicMap
