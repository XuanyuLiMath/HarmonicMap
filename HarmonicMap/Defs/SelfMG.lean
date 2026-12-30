module

public import HarmonicMap.Defs.SelfME

/-!
# The third and fifth modes of an even radial coefficient

III.6B.4 of `main.tex`. These are the centered coefficients
of (ET2). The constant offset in (RE12) is separate.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- The third mode with positive leading term. -/
noncomputable def selfMGThree (t : ℝ) : ℝ :=
  Real.sqrt (1 - t ^ 2) * (t ^ 2 - 1 / 9) / Real.sqrt (32 / 2079)

/-- Its derivative in cylindrical height. -/
noncomputable def selfMGT (t : ℝ) : ℝ :=
  t * Real.sqrt (1 - t ^ 2) * (19 / 9 - 3 * t ^ 2) / Real.sqrt (32 / 2079)

/-- The fifth mode with positive leading term. -/
noncomputable def selfMGFive (t : ℝ) : ℝ :=
  Real.sqrt (1 - t ^ 2) * ((t ^ 2) ^ 2 - 6 * t ^ 2 / 13 + 3 / 143) /
    Real.sqrt (32 / 2079 * (216 / 5577))

/-- The diagonal entry in (ET2). -/
noncomputable def selfMGD : ℝ := 6.3536 * (448 / 99 + 360 / 143 + 5) - 50.2

/-- The absolute value of the mixed entry in (ET2). -/
noncomputable def selfMGC : ℝ := 190.608 * Real.sqrt (72 / 1859)

/-- Polarized part of the radial energy with constant weights. -/
noncomputable def selfMGForm (ν : Measure ℝ) (W D V F : ℝ → ℝ) : ℝ :=
  6.3536 * (∫ t, D t * F t ∂ν) - 50.2 * (∫ t, W t * V t ∂ν)

/-- The basic quadratic form in (ET2). -/
noncomputable def selfMGBase (ν : Measure ℝ) (W D : ℝ → ℝ) : ℝ :=
  6.3536 * (∫ t, D t ^ 2 ∂ν) - 50.2 * (∫ t, W t ^ 2 ∂ν)

/-- The full radial energy before dropping the weighted part. -/
noncomputable def selfMGEnergy (ν : Measure ℝ) (W D : ℝ → ℝ) : ℝ :=
  let s := fun t : ℝ => 1 - t ^ 2
  (∫ t, (6.3536 + 1.14 * s t) * D t ^ 2 ∂ν) -
    50.2 * (∫ t, W t ^ 2 ∂ν) - 13.5 * (∫ t, s t * W t ^ 2 ∂ν)

end HarmonicMap
