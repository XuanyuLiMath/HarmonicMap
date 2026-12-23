module

public import HarmonicMap.Defs.SixSphereComparison
public import HarmonicMap.SixSphere.AngularEnergy
public import HarmonicMap.SixSphere.AngularInverse
public import HarmonicMap.SixSphere.ArrayTrace
public import HarmonicMap.SixSphere.ExteriorProducts
public import HarmonicMap.SixSphere.ThirdHarmonic

/-!
# II.3: the scalar comparison (E.12)

`main.tex` lines 1338–1675. Consumes II.A.1 and all of II.B.2–II.B.5. The chapters II.5 and II.D
repeat this argument for tests with a diagonal correction, so the proof should pass through the
inequality before (E.GC), which holds for every array (see `PART2_PLAN.md`).
-/

@[expose] public section

namespace HarmonicMap

/-- **Chapter II.3, (E.12).** Assume (E.1). Let `T` be a test without diagonal correction, with
`a + b = 1`, `c > 0` and `r ∈ {6, 7}`, such that `H^{[r]}(W) ≥ 0`. Then for all constants `P` with
the conditions of II.3.3 the right-hand side of (E.12) is at most `0`. -/
theorem comparison_sum_nonpos {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    {T : TestCoeffs} (hT : T.IsPlain) (htr : 0 ≤ testTrace u e x T)
    {P : ComparisonParams} (hP : (Comparison.mk T P (sixHarmonics u x)).Admissible)
    (hDf : IsLinearBound u T.r P.Df) :
    (Comparison.mk T P (sixHarmonics u x)).sum ≤ 0 := by
  sorry

end HarmonicMap
