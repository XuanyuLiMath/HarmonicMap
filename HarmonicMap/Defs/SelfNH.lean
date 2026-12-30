module

public import HarmonicMap.Defs.SelfMO
public import HarmonicMap.Defs.SelfMY

/-!
# Signed projections in the products

III.7B.5 of `main.tex`. Project onto the first four odd
degrees. The radius is the common factor of the four polynomials.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- The seventh mode in the first angular sector, with positive leading term. -/
noncomputable def selfNHSeven (t : ℝ) : ℝ :=
  let x := t ^ 2
  Real.sqrt (1 - x) * (x ^ 3 - 15 / 17 * x ^ 2 + 3 / 17 * x - 1 / 221) /
    Real.sqrt (2048 / 71454383)

/-- The residual squared norm after removing degrees one, three, five and seven. -/
noncomputable def selfNHTail (ν : Measure ℝ) (F : ℝ → ℝ) : ℝ :=
  selfMOTail ν F - (∫ z, selfNHSeven z * F z ∂ν) ^ 2

/-- One column in (EV13) and (7B.4), or one coefficient in (7B.5). -/
def selfNHTable (ν : Measure ℝ) (F : ℝ → ℝ) (a b c d e f u : ℝ) : Prop :=
  (∫ z, selfMGThree z * F z ∂ν) ∈ Set.Icc a b ∧
  (∫ z, selfMGFive z * F z ∂ν) ∈ Set.Icc c d ∧
  (∫ z, selfNHSeven z * F z ∂ν) ∈ Set.Icc e f ∧ selfNHTail ν F ≤ u ^ 2

/-- The four unnormalized projections and the squared mass in the radius variable. -/
def selfNHRaw (ν : Measure ℝ) (F : ℝ → ℝ) (X Y Z W T : ℝ) : Prop :=
  let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
  let x := fun t : ℝ => 1 - r t ^ 2
  (∫ t, r t * F (r t) ∂ν) = X ∧
  (∫ t, r t * (x t - 1 / 9) * F (r t) ∂ν) = Y ∧
  (∫ t, r t * ((x t) ^ 2 - 6 / 13 * x t + 3 / 143) * F (r t) ∂ν) = Z ∧
  (∫ t, r t * ((x t) ^ 3 - 15 / 17 * (x t) ^ 2 + 3 / 17 * x t - 1 / 221) * F (r t) ∂ν) = W ∧
  (∫ t, F (r t) ^ 2 ∂ν) = T

end HarmonicMap
