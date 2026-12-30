module

public import HarmonicMap.Defs.SelfLK
public import HarmonicMap.Defs.SelfLH

/-!
# The tangent forms for the three angular columns

III.6B.2 of `main.tex`. The two low modes are kept separately
from the total mass to simplify pairing with either source.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- Intercept of the lowering column in (EV5). -/
noncomputable def selfLLCY (p g d τ : ℝ) : ℝ :=
  28.388 - 11.5 * p + 14 + 3.28 * g - d - τ

/-- Slope of the lowering column in (EV5). -/
noncomputable def selfLLLY (p g τ : ℝ) : ℝ :=
  -24.492 + 5.75 * p + 3.28 * g + 6 * τ

/-- Intercept of the raising column in (EV5). -/
noncomputable def selfLLCA (p g d τ : ℝ) : ℝ :=
  47.378 - 11.5 * p + 0.8 * g - d - τ

/-- Slope of the raising column in (EV5). -/
noncomputable def selfLLLA (p g τ : ℝ) : ℝ :=
  -43.372 + 5.75 * p + 0.8 * g + 6 * τ

/-- The integrand after replacing the potential by its tangent. -/
noncomputable def selfLLForm (C L k b t M U : ℝ) : ℝ :=
  let s := 1 - t ^ 2
  (C + L * t ^ 2 + k * (12 / s)) * M + (b + 1.14 * s + k / s) * U

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A radial coefficient with values in the angular Hilbert space. -/
noncomputable def selfLLCoeff (ν : Measure ℝ) (f : ℝ → E) (j : ℕ) : E :=
  ∫ t, selfZonal j t • f t ∂ν

/-- The low block and the high remainder in (EV5), using total mass. -/
noncomputable def selfLLBound (ν : Measure ℝ) (C L k τ b : ℝ) (f : ℝ → E) : ℝ :=
  let m := selfLLCoeff ν f 0
  let n := selfLLCoeff ν f 2
  let D := selfLKD ν C L k τ b
  (selfLKA ν C L k τ - D) * ‖m‖ ^ 2 + 2 * selfLKP ν L k τ * ⟪m, n⟫ +
    (selfLKReduced ν C L k τ b - D) * ‖n‖ ^ 2 + D * (∫ t, ‖f t‖ ^ 2 ∂ν)

end HarmonicMap
