module

public import HarmonicMap.Defs.SelfLT

/-!
# Weighted derivative of the fixed quadratic shift

III.6B.4 and III.7B.5 of `main.tex`. The derivative is taken in
cylindrical height, so each polynomial derivative carries 1 − t².
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)

/-- The weighted derivative of a single zonal polynomial. -/
noncomputable def selfMQT (j : ℕ) (t : ℝ) : ℝ :=
  (2 * (j : ℝ) + 5) * selfZonalLower j * selfZonal (j - 1) t - (j : ℝ) * t * selfZonal j t

/-- The derivative of the fixed shift in one column. -/
noncomputable def selfMQDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure ℝ) (A P Z D : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  let x := selfLLCoeff ν f 0
  let y := selfLLCoeff ν f 2
  selfMQT 2 t • selfLRTwo A P Z x y + selfMQT 4 t • selfLRFour D (selfLLCoeff ν f 4)

/-- Together the three columns give the derivative in (FL2). -/
noncomputable def selfMQStar (ν : Measure ℝ) (p g δ c : ℝ) (u : ℝ → 𝓢) (t : ℝ) : 𝓢 :=
  (selfMQDeriv ν (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c)
      (fun t => (u t).1) t,
    selfMQDeriv ν (selfLPA 41.1 7.06 p g δ c) (selfLPP (-6.99) 2.255 p g δ)
      (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c)
      (fun t => (u t).2.1) t,
    fun i => selfMQDeriv ν (selfLPA 58 7.06 p g δ c) (selfLPP (-9.08) 2.255 p g δ)
      (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c)
      (fun t => (u t).2.2 i) t)

end HarmonicMap
