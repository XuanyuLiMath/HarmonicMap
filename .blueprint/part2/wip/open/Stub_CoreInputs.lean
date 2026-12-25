module

public import P2.EvenSums
public import P2.TestSlopes

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

theorem transposeMass_le (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (j : ℕ) :
    transposeMass u j ≤ x 0 * degreeMass u j := by
  sorry

end HarmonicMap
