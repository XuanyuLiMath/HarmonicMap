module

public import HarmonicMap.Defs.SelfLC

/-!
# Terms left after collecting the low quadratic sources

III.6A.5 and III.6B.2–3 of `main.tex`. Keep the cost of the
shifts separate from the linear terms. Only the high part of the
average remains paired with the quadratic.
-/

open MeasureTheory Matrix
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The constants from both shifted squares in (EV10). -/
noncomputable def selfLCCost (b v : 𝔽) (t : ℝ) : ℝ :=
  14 / 5 * ‖selfLCMean b v t‖ ^ 2 +
    (5.5 * 45 ^ 2 * 5 / 66 ^ 2) * t ^ 2 * (1 - 0.8 * t ^ 2) ^ 2 * ‖b‖ ^ 2

/-- The two pure lowering costs returned to (EC3). -/
noncomputable def selfLCPure (y z : 𝓑) : ℝ :=
  14 * ‖selfLBLower y‖ ^ 2 + 5.5 * ‖selfLBLower z‖ ^ 2

/-- The part of the angular pairing which is linear in the high mean. -/
noncomputable def selfLCHigh (S : 𝕄) (f : 𝔽) (t : ℝ) (y : 𝓑) : ℝ :=
  216 * Real.sqrt (1 - t ^ 2) * ⟪selfModeContract (selfLBField S), selfModeAxis f y⟫

/-- The derivative transfer which integrates to zero in (EV9). -/
noncomputable def selfLCDiv (b : 𝔽) (t : ℝ) (y z : 𝓑) : ℝ :=
  t * (1 - 0.8 * t ^ 2) * selfLBY b z +
    (1 - 9.4 * t ^ 2 + 7.2 * (t ^ 2) ^ 2) * selfLBY b y

end HarmonicMap
