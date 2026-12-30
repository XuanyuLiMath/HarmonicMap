module

public import HarmonicMap.Sphere.CurrentOperator

/-!
# Continuity of the angular current

III.4C.2, (4C.4) of `main.tex`. The angular rotations use the first
derivatives of the homogeneous extension away from the origin.
Their finite sums give continuous coordinates on the angular sphere.
-/

open Metric
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- Smoothness of the homogeneous extension gives a continuous angular current. -/
theorem self_aw_four_continuous {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) :
    Continuous (fun η : 𝕋 => currentOperator B η) := by
  have hc (j : Fin 6) : ContinuousOn (fun x : 𝔽 => x j) {0}ᶜ :=
    (EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ).continuous.continuousOn
  have hD (k : Fin 6) (v : 𝔽) :
      ContinuousOn (fun x => fderiv ℝ (homExt fun w => B w k) x v) {0}ᶜ := by
    have hg := contDiffOn_homExt_CLM_comp (EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ) hB
    exact (hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
      (by exact_mod_cast le_top)).clm_apply continuousOn_const
  have hη (η : 𝕋) : (η : 𝔽) ∈ ({0}ᶜ : Set 𝔽) :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp η.2).trans_ne one_ne_zero)
  have h : Continuous (fun η : 𝕋 => fun a : Fin 6 => currentOperator B η a) := by
    refine continuous_pi fun a => ?_
    change Continuous (fun η : 𝕋 => ∑ k, angularDeriv a k (fun w => B w k) η)
    refine continuous_finsetSum _ fun k _ => ?_
    exact (((hc a).mul (hD k _)).sub ((hc k).mul (hD k _))).comp_continuous
      continuous_subtype_val hη
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).comp h

end HarmonicMap
