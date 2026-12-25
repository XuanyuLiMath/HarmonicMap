module

public import P2.OddReserve
public import HarmonicMap.SixSphere.EightColumns
public import HarmonicMap.Defs.SixSphereExterior

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {k : ℕ} {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- The comparison before the estimate of the third harmonic. -/
theorem third_harmonic_core (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    -0.66 + (1.16 - 0.02 * (sixHarmonics u x).z) * (sixHarmonics u x).m
        + 0.02 * spread x * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
        - (0.10 + 0.13 * (x 0 - 1)) * (sixHarmonics u x).rOdd + 0.36 * (sixHarmonics u x).deltaPhi
        + (∑' i : ℕ, (0.3 * (sphericalEigenvalue 6 (2 * i) - 6) * (sixHarmonics u x).q (2 * i)
          + (0.13 * (sphericalEigenvalue 6 (2 * i) - 24) - 0.4 * sphericalEigenvalue 6 (2 * i)
              - 2.1) * (sixHarmonics u x).M (2 * i)
          + 0.18 * (cDegree (2 * i) - 22) * (sixHarmonics u x).N (2 * i)))
        + (11.7 * (6 / 13 * (sixHarmonics u x).q 3 - (sixHarmonics u x).M 3)
          - 3.96 * (weightedPair u 1 / (linkEnergy u - 6))) ≤ 0 := by
  sorry

end HarmonicMap
