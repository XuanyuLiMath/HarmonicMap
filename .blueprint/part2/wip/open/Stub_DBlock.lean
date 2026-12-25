module

public import HarmonicMap.Defs.SixSphereExterior
public import HarmonicMap.Defs.SixSphereMoments

/-!
# POSIT stubs for block D (`AngularFrame` / `AxisIntegrals` / `AngularVariance`), owned by the
block-D prover.

These are the genuine recursion points of the moment analysis of II.B.5: the frame identity
`∫ |V| = μ` (D2), the weight bounds (E.INV) for `a_*` (D7b), and the two (E.ID) estimates
(D12, D13).  When the block-D prover's files land, the import `P2.Stub_DBlock` is replaced by them.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- (D2) In a singular frame, `∫_{S⁶} |V| = μ = lengthMean x`. -/
theorem lengthMean_eq_integral_normalizedHarmonic {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ‖normalizedHarmonic u ξ‖ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7))) = lengthMean x := by
  sorry

/-- (E.INV, D7b) The bounds for `a_* = lengthWeight s x`. -/
theorem inverse_moment_weight_bounds {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (hd : spread x ≤ 1.35) :
    √(firstHarmonicMass u) / lengthMean x ≤ lengthWeight (firstHarmonicMass u) x ∧
      lengthWeight (firstHarmonicMass u) x ≤ √(firstHarmonicMass u * (1 + 2 * spread x / 9)) := by
  sorry

/-- (E.ID, D12 + D13) The two inverse-moment estimates for every admissible constant `C`. -/
theorem inverse_moment_id_estimates {k : ℕ}
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hd : spread x ≤ 1.35) (C : ℝ) (hC : IsInverseMomentConstant (firstHarmonicMass u) x C) :
    (∫ ξ, ‖weightedOdd u ξ - lengthWeight (firstHarmonicMass u) x • normalizedHarmonic u ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))
      ≤ firstHarmonicMass u * C * (angularDefect u x + 18 * cubicTail u)) ∧
    evenContractionMass u ≤ C * (angularDefect u x + 18 * cubicTail u) := by
  sorry

end HarmonicMap
