module

public import HarmonicMap.Defs.SelfLM
public import HarmonicMap.Defs.SelfLO

/-!
# The three smaller radial forms

III.7B.1 of `main.tex`. In each entry the first argument is
the intercept and the second is the slope in g. The common
diagonal deduction is c times the sum of g and δ.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- The constant diagonal in (FI1). -/
noncomputable def selfLPA (a u p g δ c : ℝ) : ℝ :=
  a - 10.7 * p + u * g + 13.24 * δ - c * (g + δ)

/-- The mixed entry in (FI1). -/
noncomputable def selfLPP (a u p g δ : ℝ) : ℝ :=
  a + 0.949 * p + u * g + 4.083 * δ

/-- The second diagonal in (FI1). -/
noncomputable def selfLPE (a u p g δ c : ℝ) : ℝ :=
  a - 8.65 * p + u * g + 33.6 * δ - c * (g + δ)

/-- The high coefficient in (FI1). -/
noncomputable def selfLPD (a u p g δ c : ℝ) : ℝ :=
  a - 5.8 * p + u * g + 34.4 * δ - c * (g + δ)

/-- The radial form of one angular column. -/
noncomputable def selfLPColumn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure ℝ) (A P Z D : ℝ) (f : ℝ → E) : ℝ :=
  selfLOForm A P Z D (selfLLCoeff ν f 0) (selfLLCoeff ν f 2) (selfLOHigh ν f)

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Sum of the three smaller radial forms in (FI1). -/
noncomputable def selfLPBound (ν : Measure ℝ) (p g δ c : ℝ) (B : ℝ → 𝓑) : ℝ :=
  selfLPColumn ν (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c)
      (fun t => selfLBLower (B t)) +
    selfLPColumn ν (selfLPA 41.1 7.06 p g δ c) (selfLPP (-6.99) 2.255 p g δ)
      (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c)
      (fun t => selfLBUpper (B t)) +
    ∑ i, selfLPColumn ν (selfLPA 58 7.06 p g δ c) (selfLPP (-9.08) 2.255 p g δ)
      (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c)
      (fun t => selfLMTangent (B t) i)

end HarmonicMap
