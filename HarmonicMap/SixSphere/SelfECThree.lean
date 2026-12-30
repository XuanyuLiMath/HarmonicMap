module

public import HarmonicMap.Defs.SelfHB
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Coefficients left at degree two

III.6A.1 of `main.tex`. Subtract the quadratic part of (EC2) from
(HB) plus the angular and kinetic contributions of (RE11). In each
component the residual spherical coefficient is retained separately.
-/

public section

namespace HarmonicMap

/-- The two rows of (EC3) with the common corrections specified below the table.

The variables Y and Z are the squared norms on the lowering subspace and its
complement. The term on the tangential part ZN is unchanged. -/
theorem self_ec_three (p r g δ c Y Z YT ZT ZN : ℝ) :
    let s := r ^ 2
    let B := 6.3536 + 1.14 * s
    let a₀ := g + δ
    let HB := selfHBY p r * Y + selfHBZ p r * Z + (B - 5.5) * YT + B * ZT +
      (6.12 + 12.67 * s) * ZN
    let RE := a₀ * ((12 / s - 1.52 - c) * (Y + Z) + (YT + ZT) / s)
    let EC := (1.60 * g / s + 0.80) *
      (0.30 * (YT + ZT) + 3.1 * (Y + Z - 0.5 * Y))
    HB + RE - EC =
      (selfHBY p r - 1.24 + g * (9.52 / s - 1.52)) * Y +
      (selfHBZ p r - 2.48 + g * (7.04 / s - 1.52)) * Z +
      (B - 5.74 + 0.52 * g / s) * YT + (B - 0.24 + 0.52 * g / s) * ZT +
      (δ * (12 / s - 1.52) - c * a₀) * (Y + Z) + δ / s * (YT + ZT) +
      (6.12 + 12.67 * s) * ZN := by
  intro s B a₀ HB RE EC
  unfold HB RE EC a₀
  ring

end HarmonicMap
