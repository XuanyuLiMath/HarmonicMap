module

public import HarmonicMap.SixSphere.Comparison
public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.SixSphere.LengthMoments

/-!
# II.D: the two last inequalities

`main.tex` lines 3728–4177. The comparison of II.3 for the seven-column tests, with the odd exterior
product retained (E.JW). Consumes II.3 (as an argument, with a diagonal correction), II.B and II.C.
-/

@[expose] public section

namespace HarmonicMap

/-- **Appendix II.D.** Under (E.1), (E.13) and (E.17), the trace inequalities (E.20) imply (E.25a)
for `.08 ≤ d` (row I, `τ = .030`) and (E.25b) for `d < .08` (row II, `τ = .0475`). -/
theorem lastSums_nonpos {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) (h17 : (sixScalars u x).SpreadBounds)
    (h20 : ∀ τ : ℝ, τ = 0.030 ∨ τ = 0.0475 ∧ spread x < 0.08 →
      0 ≤ testTrace u e x (sevenTest τ x)) :
    (0.08 ≤ spread x → lastSumI x (sixScalars u x).z ≤ 0) ∧
      (spread x < 0.08 → lastSumII x (sixScalars u x).z ≤ 0) := by
  sorry

end HarmonicMap
