module

public import HarmonicMap.Defs.SelfLL

/-!
# The low block and the common high coefficient

III.6B.2–3 of `main.tex`. Use this form for (EV5) or for any
of the smaller forms from (FI1). The real argument R denotes
the squared mass outside the low block.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A low symmetric block and a scalar coefficient on its orthogonal complement. -/
noncomputable def selfLOForm (A P Z D : ℝ) (x y : E) (R : ℝ) : ℝ :=
  A * ‖x‖ ^ 2 + 2 * P * ⟪x, y⟫ + Z * ‖y‖ ^ 2 + D * R

/-- The inverse quadratic form in (EV6). -/
noncomputable def selfLOInverse (A P Z D : ℝ) (x y : E) (R : ℝ) : ℝ :=
  (Z * ‖x‖ ^ 2 - 2 * P * ⟪x, y⟫ + A * ‖y‖ ^ 2) / (A * Z - P ^ 2) + D⁻¹ * R

/-- The squared mass of the profile after removing the two low modes. -/
noncomputable def selfLOHigh (ν : Measure ℝ) (f : ℝ → E) : ℝ :=
  (∫ t, ‖f t‖ ^ 2 ∂ν) - (‖selfLLCoeff ν f 0‖ ^ 2 + ‖selfLLCoeff ν f 2‖ ^ 2)

end HarmonicMap
