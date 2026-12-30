module

public import HarmonicMap.Defs.SelfMIParameters
public import HarmonicMap.Defs.SelfMG
public import HarmonicMap.Defs.SelfMD

/-!
# The three radial terms after subtracting the two inverse costs

III.6B.4 and III.7C.1 of `main.tex`. The energy contains the entire
derivative part. The scalar mass is estimated using the potential
bounds at each radius.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- A scalar radial entry of (ET) after expanding the fixed shift. -/
noncomputable def selfMJEntry (t w d v : ℝ) : ℝ :=
  let s := 1 - t ^ 2
  (6.3536 + 1.14 * s) * d ^ 2 - (50.2 + 13.5 * s) * w ^ 2 + v * w ^ 2

/-- The integral of a potential against a squared profile. -/
noncomputable def selfMJMass (ρ : Measure ℝ) (P W : ℝ → ℝ) : ℝ :=
  ∫ t, P (t ^ 2) * W t ^ 2 ∂ρ

/-- A radial entry with a constant lower bound on the potential. -/
noncomputable def selfMJRow (ρ : Measure ℝ) (η m : ℝ) (W D : ℝ → ℝ) : ℝ :=
  η * selfMGEnergy ρ W D + m * ∫ t, W t ^ 2 ∂ρ

/-- The shift gives the two additional linear terms in (FL2). -/
noncomputable def selfMJLinear (h₀ u h : ℝ) (S₀ S : 𝕄) : ℝ :=
  2 * u * (h₀ * h - ∑ i, ∑ j, S₀ i j * S i j)

end HarmonicMap
