module

public import HarmonicMap.SixSphere.ArrayTrace
public import HarmonicMap.SixSphere.Projection

/-!
# II.1: the first harmonic in higher target dimensions

`main.tex` lines 885–1208. Uses II.A.1 (`reducedTrace_eq` with `r = k`), II.A.2, II.A.3 and
`eq:single` (`shiftedJacobiForm_linkTestField_le`).
-/

open Metric Matrix
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- **Chapter II.1.** Let `k ≥ 7` and let `u : S⁶ → S^k` be a nonconstant stable link. Either
`u = A ξ` is an isometric embedding, or there is a singular frame for which the bounds (E.1) hold;
in particular `t = E - 6 > 0`. -/
theorem isometry_or_initialBounds {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ O : Matrix (Fin (k + 1)) (Fin 7) ℝ, Oᵀ * O = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ = toEuclideanLin O ξ) ∨
    ∃ (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (x : Fin 7 → ℝ),
      IsSingularFrame u e x ∧ (sixScalars u x).InitialBounds := by
  sorry

end HarmonicMap
