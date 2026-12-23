module

public import HarmonicMap.SixSphere.EightColumns

/-!
# II.6: the seventh column

`main.tex` lines 2290–2551. The omitted heights need not have mean zero. Consumes the column formula
(E.8)–(E.9) of II.2 and the moments (E.L) of II.B.1.
-/

@[expose] public section

namespace HarmonicMap

/-- **Chapter II.6, (E.20).** Under (E.1), (E.13) and (E.17), the seven-column tests have
`H^{[6]}(W) ≥ 0` for `τ = .030`, and for `τ = .0475` if `d < .08`. -/
theorem sevenTest_trace_nonneg {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) (h17 : (sixScalars u x).SpreadBounds)
    {τ : ℝ} (hτ : τ = 0.030 ∨ τ = 0.0475 ∧ spread x < 0.08) :
    0 ≤ testTrace u e x (sevenTest τ x) := by
  sorry

end HarmonicMap
