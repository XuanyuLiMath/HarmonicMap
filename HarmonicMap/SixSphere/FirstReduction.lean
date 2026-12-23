module

public import HarmonicMap.Defs.SixSphereComparison
public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.SixSphere.LengthMoments

/-!
# II.4: the first three reductions

`main.tex` lines 1677–1917. Consumes (E.1), (E.12) for the test (E.10), II.B.1 and II.C.
-/

@[expose] public section

namespace HarmonicMap

/-- **Chapter II.4.** The bounds (E.1) and the comparison (E.12) for the test (E.10), used with the
three rows of constants of lines 1691–1698, imply the bounds (E.13). -/
theorem reducedBounds_of_comparison {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h12 : ∀ P : ComparisonParams, (Comparison.mk firstTest P (sixHarmonics u x)).Admissible →
      IsLinearBound u firstTest.r P.Df →
      (Comparison.mk firstTest P (sixHarmonics u x)).sum ≤ 0) :
    (sixScalars u x).ReducedBounds := by
  sorry

end HarmonicMap
