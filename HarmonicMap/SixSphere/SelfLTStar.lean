module

public import HarmonicMap.Defs.SelfLT
import HarmonicMap.SixSphere.SelfZonalBasic

/-!
# Continuity of the minimizing quadratic

III.6B.3 and III.7B.4 of `main.tex`. The source enters only through
three fixed coefficients. Their zonal polynomials are continuous on ℝ.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)

/-- A single minimizing column is a continuous polynomial in height. -/
theorem self_lt_poly (ν : Measure ℝ) (A P Z D : ℝ) (u : ℝ → 𝓛) :
    Continuous (selfLRStar ν A P Z D u) := by
  unfold selfLRStar selfLRPoly
  exact (continuous_const.add ((self_zonal_continuous 2).smul continuous_const)).add
    ((self_zonal_continuous 4).smul continuous_const)

/-- Joint continuity of the lowering, raising and tangential columns in height. -/
theorem self_lt_star (ν : Measure ℝ) (p g δ c : ℝ) (u : ℝ → 𝓢) :
    Continuous (selfLTStar ν p g δ c u) := by
  unfold selfLTStar
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (continuous_pi fun i => ?_))
  · apply self_lt_poly
  · apply self_lt_poly
  · apply self_lt_poly

end HarmonicMap
