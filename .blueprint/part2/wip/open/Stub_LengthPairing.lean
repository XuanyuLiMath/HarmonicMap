module

public import HarmonicMap.Defs.SixSphereExterior
public import HarmonicMap.Defs.SixSphereMoments
public import HarmonicMap.Defs.SixSphereHarmonics

/-!
# POSIT stub for block F, lemma F4 (`LengthPairing`), the (E.EM2) energy–momentum estimate.

This is the single remaining genuine-math recursion point of block F used by the assembly: the
Green-identity + moment bound of `main.tex` lines 3423–3445.  Its own prerequisites (F1, F2, F3 and
the block-B series `B4`) are the deeper recursion points; it is stated here so the assembly can be
wired, to be replaced by the real `LengthPairing.energy_momentum_estimate`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- (E.EM2, F4) The energy–momentum estimate, conjunct 5 of II.B.5. -/
theorem energy_momentum_estimate {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    14 * ‖weightedEvenMean u‖ ^ 2 / (linkEnergy u - 6)
      ≤ 1.2 * (sixHarmonics u x).θ * (sixHarmonics u x).q 2
        + 21 * lengthVariance x 1 * (sixHarmonics u x).U := by
  sorry

end HarmonicMap
