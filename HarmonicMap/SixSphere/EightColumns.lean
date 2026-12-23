module

public import HarmonicMap.SixSphere.ArrayTrace

/-!
# II.2: reducing the number of columns

`main.tex` lines 1210–1336. The column formula (E.8)–(E.9) is proved here and used again in II.5.1
and II.6; its proof consumes II.A.1.
-/

@[expose] public section

namespace HarmonicMap

/-- **Chapter II.2.** Under (E.1), `H^{[7]}(W) ≥ 0` for the test (E.10) with eight retained
columns. -/
theorem firstTest_trace_nonneg {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds) :
    0 ≤ testTrace u e x firstTest := by
  sorry

end HarmonicMap
