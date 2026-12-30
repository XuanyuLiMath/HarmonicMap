module

public import HarmonicMap.Defs.SelfLR
public import HarmonicMap.Defs.SelfLC

/-!
# Signed low projections on two vectors

III.7B.2 of `main.tex`. Each row controls a vector profile
before the angular column map. The same signed witnesses are
used for the inverse cost and the minimizing shift.
-/

open MeasureTheory Set

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Two signed coefficient triples with an estimate for the combined remainder. -/
def selfMZRow (ν : Measure ℝ) (x : ℝ → 𝔽) (b v : 𝔽)
    (l₀ u₀ l₁ u₁ l₂ u₂ w L₀ U₀ L₁ U₁ L₂ U₂ W : ℝ) : Prop :=
  ContinuousOn x (Icc (-1) 1) ∧
  ∃ a₀ a₁ a₂ c₀ c₁ c₂ : ℝ,
    (a₀ ∈ Icc l₀ u₀ ∧ a₁ ∈ Icc l₁ u₁ ∧ a₂ ∈ Icc l₂ u₂) ∧
    (c₀ ∈ Icc L₀ U₀ ∧ c₁ ∈ Icc L₁ U₁ ∧ c₂ ∈ Icc L₂ U₂) ∧
    selfLLCoeff ν x 0 = a₀ • b + c₀ • v ∧
    selfLLCoeff ν x 2 = a₁ • b + c₁ • v ∧
    selfLLCoeff ν x 4 = a₂ • b + c₂ • v ∧
    (∫ t, ‖selfLRTail ν x t‖ ^ 2 ∂ν) ≤ (w * ‖b‖ + W * ‖v‖) ^ 2

/-- The four vector profiles of (EV9), in lowering, raising and tangential order. -/
def selfMZData (ν : Measure ℝ) (b v : 𝔽) (h : ℝ) : Prop :=
  selfMZRow ν (selfLCVector b v h) b v
    (-2.505) (-2.443) 19.97 20.6 (-4.35) (-4.25) (h * 0.00128)
    12.45 12.53 (-0.14) 0 0 0.024 (h * 0.00088) ∧
  selfMZRow ν (selfLCLower b v) b v
    63.99 64.59 1.13 1.73 (-6.35) (-6.15) 0.75
    (-193.82) (-193.22) 5.16 5.76 2.76 2.96 0.7 ∧
  selfMZRow ν (selfLCRaise b v) b v
    (-213.8) (-211.8) 174 176 (-21.62) (-20.72) 1.88
    216.7 218.7 16.2 18.2 (-7.89) (-6.99) 1.24 ∧
  selfMZRow ν (selfLCTangent b v) b v
    97.43 99.43 (-48.3) (-46.3) 17.94 18.84 4.41
    301.7 303.7 4.5 6.5 (-5.95) (-5.05) 0.33

end HarmonicMap
