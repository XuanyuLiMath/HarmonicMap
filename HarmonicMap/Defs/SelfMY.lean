module

public import HarmonicMap.Defs.SelfLR

/-!
# Low coefficients in the radial inverse

III.7B.2 of `main.tex`. Use the three monic polynomials for
the integral calculation, then restore the positive normalizations.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- The radial function obtained by evaluating a polynomial in the radius. -/
noncomputable def selfMYRadial (F : ℝ → ℝ) (k t : ℝ) : ℝ :=
  k * F (Real.sqrt (1 - t ^ 2))

/-- Signed enclosures on the three normalized coefficients and an upper tail norm. -/
def selfMYTable (ν : Measure ℝ) (f : ℝ → ℝ) (a b c d e g u : ℝ) : Prop :=
  selfLLCoeff ν f 0 ∈ Set.Icc a b ∧ selfLLCoeff ν f 2 ∈ Set.Icc c d ∧
  selfLLCoeff ν f 4 ∈ Set.Icc e g ∧ (∫ t, ‖selfLRTail ν f t‖ ^ 2 ∂ν) ≤ u ^ 2

/-- The monic coordinates and squared mass, before scaling the source. -/
def selfMYRaw (ν : Measure ℝ) (F : ℝ → ℝ) (X Y Z T : ℝ) : Prop :=
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  (∫ t, F (r t) ∂ν) = X ∧
  (∫ t, (1 - r t ^ 2 - 1 / 7) * F (r t) ∂ν) = Y ∧
  (∫ t, ((1 - r t ^ 2) ^ 2 - 6 / 11 * (1 - r t ^ 2) + 1 / 33) * F (r t) ∂ν) = Z ∧
  (∫ t, F (r t) ^ 2 ∂ν) = T

end HarmonicMap
