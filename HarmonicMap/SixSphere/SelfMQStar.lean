module

public import HarmonicMap.Defs.SelfMQ
public import HarmonicMap.SixSphere.SelfMQPoly
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Differentiating the fixed quadratic shift

III.7B.5 of `main.tex`. Apply the polynomial derivative separately to
the lowering, raising and tangential components of the minimizing shift.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)

private theorem mq_column (ν : Measure ℝ) (A P Z D : ℝ) (f : ℝ → 𝓛) :
    Continuous (selfLRStar ν A P Z D f) ∧ Continuous (selfMQDeriv ν A P Z D f) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (selfLRStar ν A P Z D f)
        ((1 - t ^ 2)⁻¹ • selfMQDeriv ν A P Z D f t) t :=
  self_mq_poly (selfLRZero A P Z (selfLLCoeff ν f 0) (selfLLCoeff ν f 2))
    (selfLRTwo A P Z (selfLLCoeff ν f 0) (selfLLCoeff ν f 2))
    (selfLRFour D (selfLLCoeff ν f 4))

/-- All three columns of the shift have continuous weighted derivatives. -/
theorem self_mq_star (ν : Measure ℝ) (p g δ c : ℝ) (u : ℝ → 𝓢) :
    let W := selfLTStar ν p g δ c u
    let D := selfMQStar ν p g δ c u
    Continuous W ∧ Continuous D ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt W ((1 - t ^ 2)⁻¹ • D t) t := by
  intro W D
  have h₁ := mq_column ν (selfLPA 38.8 9.9 p g δ c) (selfLPP (-3.88) 2.664 p g δ)
    (selfLPE 83 21.6 p g δ c) (selfLPD 63 23.7 p g δ c) (fun t => (u t).1)
  have h₂ := mq_column ν (selfLPA 41.1 7.06 p g δ c) (selfLPP (-6.99) 2.255 p g δ)
    (selfLPE 78 17.99 p g δ c) (selfLPD 49 18.8 p g δ c) (fun t => (u t).2.1)
  have h₃ (i : Fin 6) := mq_column ν (selfLPA 58 7.06 p g δ c) (selfLPP (-9.08) 2.255 p g δ)
    (selfLPE 90 17.99 p g δ c) (selfLPD 55 18.8 p g δ c) (fun t => (u t).2.2 i)
  unfold W D selfLTStar selfMQStar
  refine ⟨h₁.1.prodMk (h₂.1.prodMk (continuous_pi fun i => (h₃ i).1)),
    h₁.2.1.prodMk (h₂.2.1.prodMk (continuous_pi fun i => (h₃ i).2.1)), ?_⟩
  intro t ht
  exact (h₁.2.2 t ht).prodMk ((h₂.2.2 t ht).prodMk
    (hasDerivAt_pi.mpr fun i => (h₃ i).2.2 t ht))

end HarmonicMap
