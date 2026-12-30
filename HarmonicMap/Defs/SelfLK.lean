module

public import HarmonicMap.Defs.SelfZonal

/-!
# The low block and the remainder of the quadratic estimate

III.6B.2 of `main.tex`. The three columns of (EV5) use the same
formulas after choosing the intercept C and slope L of the tangent.
The parameters b and k are the remaining derivative coefficient
and the coefficient of the ordinary gradient, respectively.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- The constant coefficient of rQ. -/
noncomputable def selfLKZero (ν : Measure ℝ) : ℝ :=
  ∫ t, Real.sqrt (1 - t ^ 2) * selfZonal 2 t ∂ν

/-- The second coefficient of rQ. -/
noncomputable def selfLKTwo (ν : Measure ℝ) : ℝ :=
  ∫ t, Real.sqrt (1 - t ^ 2) * selfZonal 2 t ^ 2 ∂ν

/-- Squared norm of the high part of rQ. -/
noncomputable def selfLKRest (ν : Measure ℝ) : ℝ :=
  1 - selfZonalM 2 - selfLKZero ν ^ 2 - selfLKTwo ν ^ 2

/-- Constant entry of the low block. -/
noncomputable def selfLKA (ν : Measure ℝ) (C L k τ : ℝ) : ℝ :=
  C + L / 7 + (14 + 22 / 28) * k + 10.5 * τ * selfLKZero ν ^ 2

/-- Off-diagonal entry of the low block. -/
noncomputable def selfLKP (ν : Measure ℝ) (L k τ : ℝ) : ℝ :=
  Real.sqrt (4 / 147) * L + (22 * Real.sqrt 27 / 28) * k +
    10.5 * τ * selfLKZero ν * selfLKTwo ν

/-- Second entry before the high modes have been eliminated. -/
noncomputable def selfLKE (ν : Measure ℝ) (C L k τ b : ℝ) : ℝ :=
  C + L * selfZonalM 2 + (36 - 22 / 28) * k + 10.5 * τ * selfLKTwo ν ^ 2 +
    b * selfZonalT 2 + 1.14 * (selfZonalT 2 ^ 2 / 14 + selfZonalU 2 ^ 2 / 36)

/-- Lower bound on the part perpendicular to the two low modes. -/
noncomputable def selfLKD (ν : Measure ℝ) (C L k τ b : ℝ) : ℝ :=
  C + L + 36 * k + 8 * b - 42 * τ * selfLKRest ν

/-- Coefficient available to absorb the two mixed terms. -/
noncomputable def selfLKW (L b : ℝ) : ℝ :=
  18 * b + 13.68 - L

/-- Mixed coefficient between the second and fourth modes. -/
noncomputable def selfLKFour (L b : ℝ) : ℝ :=
  L * selfZonalC 2 * selfZonalC 3 - b * selfZonalU 2 -
    1.14 * selfZonalU 2 * (selfZonalT 2 / 14 + selfZonalT 4 / 36)

/-- Mixed coefficient between the second and sixth modes. -/
noncomputable def selfLKSix : ℝ :=
  1.14 * selfZonalU 2 * selfZonalU 4 / 36

/-- Numerator in the completion cost of the two mixed terms. -/
noncomputable def selfLKG (L b : ℝ) : ℝ :=
  (selfLKFour L b + selfLKSix * (selfZonalD 6 / selfZonalA 6)) ^ 2 / selfZonalA 4 ^ 2 +
    selfLKSix ^ 2 / selfZonalA 6 ^ 2

/-- The second diagonal entry after the two mixed terms have been absorbed. -/
noncomputable def selfLKReduced (ν : Measure ℝ) (C L k τ b : ℝ) : ℝ :=
  selfLKE ν C L k τ b - selfLKG L b / selfLKW L b

/-- The right side of (EV5) for one real entry of the angular quadratic. -/
noncomputable def selfLKBound (ν : Measure ℝ) (C L k τ b m n H : ℝ) : ℝ :=
  selfLKA ν C L k τ * m ^ 2 + 2 * selfLKP ν L k τ * m * n +
    selfLKReduced ν C L k τ b * n ^ 2 + selfLKD ν C L k τ b * H

end HarmonicMap
