module

public import HarmonicMap.SixSphere.Comparison
public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.SixSphere.EightColumns
public import HarmonicMap.SixSphere.LengthMoments

/-!
# II.5: an eight-column test using the stress identity

`main.tex` lines 1919–2288. The test is `stressTest x`, with a diagonal correction. The proof
repeats the column argument of II.2 (II.5.1) and the comparison of II.3 (II.5.2), and consumes
II.B.1, II.B.2 with the `H_*` term, (E.ZD), (E.CT) and II.C.
-/

@[expose] public section

namespace HarmonicMap

/-- **Chapter II.5.** The bounds (E.1) and (E.13) imply the bounds (E.17). In particular the
smallest singular value is positive. -/
theorem spreadBounds_of_reducedBounds {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) :
    (sixScalars u x).SpreadBounds := by
  sorry

end HarmonicMap
