module

public import HarmonicMap.Defs.SixSphereComparison
public import HarmonicMap.Defs.SixSphereExterior

/-!
# STUB: (E.PE)

Input of ExteriorProducts, to be replaced by ExteriorCurrent.
-/

open MeasureTheory Metric

@[expose] public section

namespace HarmonicMap

theorem series_current_le {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs : 0 < firstHarmonicMass u) :
    (∑' i : ℕ, ((36.25 + 100 / nuDegree (2 * i)) * degreeMass u (2 * i)
        - (36.25 + 12.5 / nuDegree (2 * i)) * weightedMass u (2 * i)
        - 5 * contractionCost u (2 * i) - 52.5 * weightedPair u (2 * i)))
      - 26.25 * evenContractionMass u
      ≤ (31.25 * evenWedgeMass u + 0.8 * currentDefect u) / firstHarmonicMass u := by
  sorry

end HarmonicMap
