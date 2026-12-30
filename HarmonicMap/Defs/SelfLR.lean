module

public import HarmonicMap.Defs.SelfLQ

/-!
# Completion with the two sources on the quadratic

III.6B.3 and III.7B.3–4 of `main.tex`. Keep only the first
three even coefficients in the shift. The reserve r pays
for the fixed source on the orthogonal complement.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expansion in the first three even radial polynomials. -/
noncomputable def selfLRPoly (x y z : E) (t : ℝ) : E :=
  x + selfZonal 2 t • y + selfZonal 4 t • z

/-- The part of a radial profile above the first three even modes. -/
noncomputable def selfLRTail (ν : Measure ℝ) (f : ℝ → E) (t : ℝ) : E :=
  f t - selfLRPoly (selfLLCoeff ν f 0) (selfLLCoeff ν f 2) (selfLLCoeff ν f 4) t

/-- Constant coordinate of the shift in III.7B.4. -/
noncomputable def selfLRZero (A P Z : ℝ) (x y : E) : E :=
  (-(2 * (A - P ^ 2 / Z))⁻¹) • (x - (P / Z) • y)

/-- Second coordinate of the shift in III.7B.4. -/
noncomputable def selfLRTwo (A P Z : ℝ) (x y : E) : E :=
  (-(2 * Z)⁻¹) • y - (P / Z) • selfLRZero A P Z x y

/-- Fourth coordinate of the shift in III.7B.4. -/
noncomputable def selfLRFour (D : ℝ) (z : E) : E :=
  (-(2 * D)⁻¹) • z

/-- One component of the minimizing quadratic retained in (FL2). -/
noncomputable def selfLRStar (ν : Measure ℝ) (A P Z D : ℝ) (f : ℝ → E) : ℝ → E :=
  let x := selfLLCoeff ν f 0
  let y := selfLLCoeff ν f 2
  selfLRPoly (selfLRZero A P Z x y) (selfLRTwo A P Z x y) (selfLRFour D (selfLLCoeff ν f 4))

/-- The inverse of the low block, evaluated as in III.7B.3. -/
noncomputable def selfLRLow (A P Z : ℝ) (x y : E) : ℝ :=
  ‖y‖ ^ 2 / Z + ‖x - (P / Z) • y‖ ^ 2 / (A - P ^ 2 / Z)

/-- The fixed inverse cost in (EV10), before the factor of one quarter. -/
noncomputable def selfLRFixed (ν : Measure ℝ) (A P Z D r : ℝ) (f : ℝ → E) : ℝ :=
  selfLRLow A P Z (selfLLCoeff ν f 0) (selfLLCoeff ν f 2) +
    ‖selfLLCoeff ν f 4‖ ^ 2 / D + (∫ t, ‖selfLRTail ν f t‖ ^ 2 ∂ν) / r

/-- The varying inverse cost in (EV7), before the factor of one quarter. -/
noncomputable def selfLRVariable (ν : Measure ℝ) (L B : ℝ) (f : ℝ → E) : ℝ :=
  L⁻¹ * (∫ t, ‖f t‖ ^ 2 ∂ν) + (B⁻¹ - L⁻¹) * ‖selfLLCoeff ν f 0‖ ^ 2

end HarmonicMap
