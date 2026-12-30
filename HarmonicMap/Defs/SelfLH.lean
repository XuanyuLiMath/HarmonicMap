module

public import HarmonicMap.Defs.SelfLCTerms
public import HarmonicMap.Defs.SelfLE
public import HarmonicMap.Defs.SelfZonal

/-!
# Projection of the radius times the angular quadratic

III.6B.1–2 of `main.tex`. Both moments use the signed height law.
The second moment uses the unit zonal polynomial Q, so its
squared norm has coefficient 14 in the energy correction.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The projection onto the two even modes, with Hilbert space coefficients. -/
noncomputable def selfLHProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure ℝ) (F : ℝ → E) (t : ℝ) : E :=
  (∫ z, F z ∂ν) + (147 / 4 * (t ^ 2 - 1 / 7) : ℝ) • ∫ z, (z ^ 2 - 1 / 7 : ℝ) • F z ∂ν

/-- The coefficient of Q in the radius times an even profile. -/
noncomputable def selfLHQ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure ℝ) (F : ℝ → E) : E :=
  ∫ t, (selfZonal 2 t * Real.sqrt (1 - t ^ 2)) • F t ∂ν

/-- The residual of the radius times an even profile. -/
noncomputable def selfLHRem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure ℝ) (F : ℝ → E) (t : ℝ) : E :=
  let G := fun z : ℝ => Real.sqrt (1 - z ^ 2) • F z
  G t - selfLHProj ν G t

/-- The bracket in (EV3), summed over the target coordinates. -/
noncomputable def selfLHCost (ν : Measure ℝ) (B T : ℝ → 𝓑) : ℝ :=
  ∑ k, ((∫ t, ‖T t k‖ ^ 2 + (1 - 6 * t ^ 2) * ‖B t k‖ ^ 2 ∂ν) -
    14 * ‖selfLHQ ν (fun t => B t k)‖ ^ 2)

end HarmonicMap
