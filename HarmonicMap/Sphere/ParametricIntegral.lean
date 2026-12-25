module

public import HarmonicMap.Sphere.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuity of a parametric integral over the sphere

A real one-parameter family of functions that is jointly continuous on `ℝ × S^6` integrates to a
continuous function of the parameter.  This is the analytic input for the limit `δ → 0` in the
regularized spectral gap of chapter II.B.4.
-/

open MeasureTheory Metric

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The parametric integral of a jointly continuous family over the sphere is continuous in the
parameter. -/
theorem continuous_sphere_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E]
    {f : ℝ → sphere (0 : 𝔼 6) 1 → E}
    (hf : Continuous (fun p : ℝ × sphere (0 : 𝔼 6) 1 => f p.1 p.2)) :
    Continuous (fun δ : ℝ => ∫ ξ, f δ ξ ∂(sphereMeasure (𝔼 6))) := by
  have h := continuous_parametric_integral_of_continuous (X := ℝ)
    (Y := sphere (0 : 𝔼 6) 1) (μ := sphereMeasure (𝔼 6)) (E := E) hf isCompact_univ
  simpa only [MeasureTheory.setIntegral_univ] using h

end HarmonicMap
