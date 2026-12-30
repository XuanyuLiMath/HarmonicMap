module

public import HarmonicMap.Sphere.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuity of angular averages

III.2A.1, `main.tex` lines 10425–10445. The angular integral is
continuous in height by joint continuity on the product with the
compact five-sphere, including the two poles.
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔽) 1

/-- Angular averaging of a continuous test function depends continuously on height. -/
theorem self_angular_continuous (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (f : 𝔼 → ℝ) (hf : Continuous f) :
    Continuous fun z : ℝ =>
      ∫ ω, f (B (Real.sqrt (1 - z ^ 2) • (ω : 𝔽)) + z • a) ∂(sphereMeasure 𝔽) := by
  let F := fun (z : ℝ) (ω : 𝕊) => f (B (Real.sqrt (1 - z ^ 2) • (ω : 𝔽)) + z • a)
  have hr : Continuous fun p : ℝ × 𝕊 => Real.sqrt (1 - p.1 ^ 2) :=
    (continuous_const.sub (continuous_fst.pow 2)).sqrt
  have hF : Continuous F.uncurry :=
    hf.comp ((B.continuous.comp (hr.smul (continuous_subtype_val.comp continuous_snd))).add
      (continuous_fst.smul continuous_const))
  have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure 𝔽) hF isCompact_univ
  simpa only [setIntegral_univ] using h

end HarmonicMap
