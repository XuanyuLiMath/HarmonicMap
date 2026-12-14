module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RoundHarmonics

/-!
# The stability upper bound from `eq:all`, case `d = k = 3`

`main.tex` `lem:pairs` (lines 361–402) and `pr:low` (line 409): testing `H ≥ 0` on the fields
`W_b = P b - K_b u` over an orthonormal target basis gives `E ≤ 3 c` with `c = 1 - ‖ū‖²`.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- `eq:all` for `d = k = 3`: `E ≤ 3 (1 - ‖ū‖²)`. -/
theorem energy_le_three_c_d3 (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hu : IsStableLink 3 3 u) :
    ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 4)))
      ≤ 3 * (1 - ‖sphereAverage u‖ ^ 2) := by
  sorry

end HarmonicMap
