module

public import HarmonicMap.Defs.SelfLL
public import HarmonicMap.Defs.SelfHBForm

/-!
# Angular splitting of the quadratic estimate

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

/-- Tangential component of the quadratic field. -/
noncomputable def selfLMTangent (B : 𝓑) : 𝓑 :=
  fun i => B i - (selfModeEmbed 2 (selfModeU 2) (selfLBUpper B) i +
    selfModeEmbed 2 (selfModeV 2) (selfLBLower B) i)

/-- The contribution of the three columns in (EV5). -/
noncomputable def selfLMBound (ν : Measure ℝ) (p g δ c τ : ℝ) (B : ℝ → 𝓑) : ℝ :=
  let d := (1.52 + c) * (g + δ)
  let k := 0.52 * g + δ
  let b := 6.1136 - τ
  let C := selfLLCA p g d τ
  let L := selfLLLA p g τ
  selfLLBound ν (selfLLCY p g d τ) (selfLLLY p g τ) k τ b (fun t => selfLBLower (B t)) +
    selfLLBound ν C L k τ b (fun t => selfLBUpper (B t)) +
    ∑ i, selfLLBound ν (C + 18.79) (L - 12.67) k τ b (fun t => selfLMTangent (B t) i)

end HarmonicMap
