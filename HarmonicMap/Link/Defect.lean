module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RoundHarmonics

/-!
# Positivity of the defect of a nonconstant link

`main.tex` line 346: for a nonconstant link, `c = 1 - ‖ū‖² > 0`.
-/

open MeasureTheory Metric

@[expose] public section

namespace HarmonicMap

/-- A nonconstant smooth link has positive defect `1 - ‖ū‖²`. -/
theorem defect_pos (d k : ℕ)
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, u ξ ≠ u η) :
    0 < 1 - ‖sphereAverage u‖ ^ 2 := by
  sorry

end HarmonicMap
