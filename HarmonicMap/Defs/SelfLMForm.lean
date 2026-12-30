module

public import HarmonicMap.Defs.SelfLM

/-!
# The tangent energy of the quadratic profile

III.6B.2 of `main.tex`. The tangential column retains all
six components. The other two columns use their normalized
scalar harmonic coordinates.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The three tangent integrands in (EV5), before the moment correction. -/
noncomputable def selfLMForm (p g δ c τ t : ℝ) (B T : 𝓑) : ℝ :=
  let d := (1.52 + c) * (g + δ)
  let k := 0.52 * g + δ
  let b := 6.1136 - τ
  let C := selfLLCA p g d τ
  let L := selfLLLA p g τ
  selfLLForm (selfLLCY p g d τ) (selfLLLY p g τ) k b t
      (‖selfLBLower B‖ ^ 2) (‖selfLBLower T‖ ^ 2) +
    selfLLForm C L k b t (‖selfLBUpper B‖ ^ 2) (‖selfLBUpper T‖ ^ 2) +
    ∑ i, selfLLForm (C + 18.79) (L - 12.67) k b t
      (‖selfLMTangent B i‖ ^ 2) (‖selfLMTangent T i‖ ^ 2)

end HarmonicMap
