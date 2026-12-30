module

public import HarmonicMap.Defs.SelfCyl
import HarmonicMap.SixSphere.SelfAngularFrame
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Uniqueness of angular profiles on the closed height interval

III.2A.1 and III.4E.3 of `main.tex`. Continuous representatives of one
round field agree everywhere on the sphere because every nonempty open
set has positive measure. Their restrictions agree even at the poles.
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The round field determines its angular profile at each admissible height. -/
theorem self_cyl_unique {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U V : ℝ → 𝓗}
    (hu : selfCylProfile e φ U) (hv : selfCylProfile e φ V) :
    ∀ z ∈ Set.Icc (-1 : ℝ) 1, U z = V z := by
  dsimp only [selfCylProfile] at hu hv
  obtain ⟨f, hf, hφ, hU⟩ := hu
  obtain ⟨g, hg, hψ, hV⟩ := hv
  have : (sphereMeasure 𝔼).IsOpenPosMeasure := by
    unfold sphereMeasure
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have he : (fun ξ : 𝕊 => f ξ) = fun ξ : 𝕊 => g ξ :=
    Measure.eq_of_ae_eq (hφ.symm.trans hψ)
      (continuous_sphere_restrict hf.continuousOn) (continuous_sphere_restrict hg.continuousOn)
  obtain ⟨B, hB, ho, -⟩ := self_angular_frame e
  intro z hz
  have hr : 0 ≤ 1 - z ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1)]
  refine Lp.ext ((hU z hz).trans (Filter.EventuallyEq.trans ?_ (hV z hz).symm))
  refine Filter.Eventually.of_forall fun η => ?_
  let X := B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • e (Fin.last 6)
  have hx : ‖X‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold X
    rw [self_angular_norm B _ ho (e.norm_eq_one _), norm_smul, mem_sphere_zero_iff_norm.mp η.2,
      mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr, sub_add_cancel, one_pow]
  have hfg : f X = g X := congrFun he ⟨X, mem_sphere_zero_iff_norm.mpr hx⟩
  simpa only [X, hB] using hfg

end HarmonicMap
