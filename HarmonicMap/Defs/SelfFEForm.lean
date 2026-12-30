module

public import HarmonicMap.Defs.SelfWRWeight
public import Mathlib.Analysis.Real.Sqrt

/-!
# Radial form of the strong angular constant

III.5C.1 of `main.tex`, (5C.1) and (FE2). The potential contains the
constant term of the current and the contribution of (AK0).
-/

@[expose] public section

namespace HarmonicMap

/-- The potential Vₛ before the lower estimate at the equator. -/
noncomputable def selfFEPotential (t : ℝ) : ℝ :=
  let x := t ^ 2
  let s := 1 - x
  let k := 1 + 0.10 * x
  let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
  let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
    1.14 * (1 - 7 * x)
  let D₀ := Real.sqrt s * (39.6812 - 9.8865 * x)
  let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
  (-5) * A - D₀ - 5 * lam + (5 / 6) * V₀

/-- The density of the form on angular constants with kinetic coefficient c + 1.14s. -/
noncomputable def selfFEForm (c t D F : ℝ) : ℝ :=
  (c + 1.14 * (1 - t ^ 2)) * D ^ 2 + selfFEPotential t * F ^ 2

end HarmonicMap
