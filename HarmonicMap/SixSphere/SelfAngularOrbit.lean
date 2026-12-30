module

public import HarmonicMap.SixSphere.SelfAngularHaar
public import HarmonicMap.Sphere.Measure
import HarmonicMap.Sphere.Isometry
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Angular averaging on the five-sphere

III.2A.1, `main.tex` lines 10425–10445. Right invariance makes the orbit
integral constant on the sphere. Averaging over the starting point identifies
that constant with angular probability.
-/

open MeasureTheory Metric
open scoped InnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓖" => unitary (𝔽 →L[ℝ] 𝔽)
local notation "𝕊" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem orbit_const (ν : Measure 𝓖) [Measure.IsMulRightInvariant ν]
    (f : 𝔽 → ℝ) (y w : 𝔽) (h : ‖y‖ = ‖w‖) :
    (∫ R : 𝓖, f ((R : 𝔽 →L[ℝ] 𝔽) w) ∂ν) =
       ∫ R : 𝓖, f ((R : 𝔽 →L[ℝ] 𝔽) y) ∂ν := by
  let L := Submodule.reflection (ℝ ∙ (y - w))ᗮ
  let A : 𝓖 := Unitary.linearIsometryEquiv.symm L
  have ha : (A : 𝔽 →L[ℝ] 𝔽) y = w := Submodule.reflection_sub h
  rw [← ha]
  exact integral_mul_right_eq_self (μ := ν) (fun R : 𝓖 => f ((R : 𝔽 →L[ℝ] 𝔽) y)) A

/-- Average an angular test function over the orbit of any unit vector. -/
theorem self_angular_orbit (ν : Measure 𝓖) [IsProbabilityMeasure ν]
    [Measure.IsMulRightInvariant ν] (f : 𝔽 → ℝ) (hf : Continuous f)
    (y : 𝔽) (hy : ‖y‖ = 1) :
    (∫ R : 𝓖, f ((R : 𝔽 →L[ℝ] 𝔽) y) ∂ν) = ∫ ω, f (ω : 𝔽) ∂σ := by
  let := self_angular_group_compact
  let g := fun (ω : 𝕊) (R : 𝓖) => f ((R : 𝔽 →L[ℝ] 𝔽) ω)
  have hc : Continuous (Function.uncurry g) :=
    hf.comp ((continuous_subtype_val.comp continuous_snd).clm_apply
      (continuous_subtype_val.comp continuous_fst))
  have hi : Integrable (Function.uncurry g) ((σ).prod ν) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_integral_swap hi
  have hp (ω : 𝕊) : (∫ R, g ω R ∂ν) = ∫ R : 𝓖, f ((R : 𝔽 →L[ℝ] 𝔽) y) ∂ν :=
    orbit_const ν f y ω (hy.trans (mem_sphere_zero_iff_norm.mp ω.property).symm)
  have hq (R : 𝓖) : (∫ ω, g ω R ∂σ) = ∫ ω, f (ω : 𝔽) ∂σ :=
    sphere_integral_comp_isometry (d := 5) (Unitary.linearIsometryEquiv R) f
  simpa only [hp, hq, integral_const, probReal_univ, one_smul] using h

/-- The orbit formula at every radius, including a collapsed polar slice. -/
theorem self_angular_scaled (ν : Measure 𝓖) [IsProbabilityMeasure ν]
    [Measure.IsMulRightInvariant ν] (f : 𝔽 → ℝ) (hf : Continuous f)
    (w : 𝔽) :
    (∫ R : 𝓖, f ((R : 𝔽 →L[ℝ] 𝔽) w) ∂ν) = ∫ ω, f (‖w‖ • (ω : 𝔽)) ∂σ := by
  let y : 𝔽 := EuclideanSpace.single 0 (1 : ℝ)
  have hy : ‖y‖ = 1 := by unfold y; rw [PiLp.norm_single]; exact norm_one
  have he : ‖‖w‖ • y‖ = ‖w‖ := by rw [norm_smul, hy, mul_one, norm_norm]
  refine (orbit_const ν f _ w he).trans ?_
  simp_rw [map_smul]
  exact self_angular_orbit ν (fun x => f (‖w‖ • x))
    (hf.comp (show Continuous (fun x : 𝔽 => ‖w‖ • x) from continuous_id.const_smul ‖w‖)) y hy

end HarmonicMap
