module

public import HarmonicMap.Defs.SelfLS
public import HarmonicMap.Defs.SelfLR

/-!
# The two inverse costs and the minimizing quadratic

III.6B.3 of `main.tex`. The three columns use the parameters
of (FI1) and (FI2). Only the first three even polynomials
contribute to the signed interaction with the varying source.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)

/-- The form of the quadratic on arbitrary angular coordinates. -/
noncomputable def selfLTForm (ν : Measure ℝ) (p g δ c : ℝ) (x : ℝ → 𝓢) : ℝ :=
  selfLPColumn ν (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c)
      (fun t => (x t).1) +
    selfLPColumn ν (selfLPA 41.1 7.06 p g δ c) (selfLPP (-6.99) 2.255 p g δ)
      (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c)
      (fun t => (x t).2.1) +
    ∑ i, selfLPColumn ν (selfLPA 58 7.06 p g δ c) (selfLPP (-9.08) 2.255 p g δ)
      (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c)
      (fun t => (x t).2.2 i)

/-- The inverse cost in (EV10) before the factor of one quarter. -/
noncomputable def selfLTFixed (ν : Measure ℝ) (p g δ c : ℝ) (u : ℝ → 𝓢) : ℝ :=
  selfLRFixed ν (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c) 2
      (fun t => (u t).1) +
    selfLRFixed ν (selfLPA 41.1 7.06 p g δ c) (selfLPP (-6.99) 2.255 p g δ)
      (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c) 2
      (fun t => (u t).2.1) +
    ∑ i, selfLRFixed ν (selfLPA 58 7.06 p g δ c) (selfLPP (-9.08) 2.255 p g δ)
      (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c) 8
      (fun t => (u t).2.2 i)

/-- The three columns of the minimizing quadratic in (FL2). -/
noncomputable def selfLTStar (ν : Measure ℝ) (p g δ c : ℝ) (u : ℝ → 𝓢) (t : ℝ) : 𝓢 :=
  (selfLRStar ν (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
      (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c)
      (fun t => (u t).1) t,
    selfLRStar ν (selfLPA 41.1 7.06 p g δ c) (selfLPP (-6.99) 2.255 p g δ)
      (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c)
      (fun t => (u t).2.1) t,
    fun i => selfLRStar ν (selfLPA 58 7.06 p g δ c) (selfLPP (-9.08) 2.255 p g δ)
      (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c)
      (fun t => (u t).2.2 i) t)

/-- The cost bounded in (EV7), before the factor of one quarter. -/
noncomputable def selfLTVariable (ν : Measure ℝ) (p g δ c : ℝ) (v : ℝ → 𝓢) : ℝ :=
  selfLRVariable ν (selfLQY p g δ c) (selfLQAY p g δ c) (fun t => (v t).1) +
    selfLRVariable ν (selfLQZ p g δ c) (selfLQAZ p g δ c) (fun t => (v t).2.1) +
    ∑ i, selfLRVariable ν (selfLQZ p g δ c) (selfLQAZ p g δ c) (fun t => (v t).2.2 i)

end HarmonicMap
