module

public import HarmonicMap.Sphere.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angular trace and its orthogonal remainder

III.4B.4, `main.tex` lines 14309–14323. Evaluate the displacement
from a scalar multiple of the angular unit vector. Taking the scalar
to be the trace gives the residual mass, and taking it to be one
gives the trace deficit.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Removing the angular trace from the strong coordinates of a unit field. -/
theorem self_delta_trace (p : 𝔽 → 𝔽) (y : 𝔽 → ℝ)
    (hp : Continuous fun η : 𝕋 => p η) (hy : Continuous fun η : 𝕋 => y η)
    (hu : ∀ η : 𝕋, ‖p η‖ ^ 2 + y η ^ 2 = 1) :
    let F := ∫ η : 𝕋, ⟪p η, (η : 𝔽)⟫ ∂σ
    let R := fun η : 𝕋 => p η - F • (η : 𝔽)
    (∫ η, ⟪R η, (η : 𝔽)⟫ ∂σ) = 0 ∧
      (∫ η, ‖R η‖ ^ 2 ∂σ) = 1 - (∫ η : 𝕋, y η ^ 2 ∂σ) - F ^ 2 ∧
      (∫ η : 𝕋, ‖p η - (η : 𝔽)‖ ^ 2 + y η ^ 2 ∂σ) = 2 * (1 - F) := by
  intro F R
  let T := fun η : 𝕋 => (⟪p η, (η : 𝔽)⟫ : ℝ)
  have iT : Integrable T σ :=
    integrable_sphere_of_continuous 5 _ (hp.inner continuous_subtype_val)
  have hs (c : ℝ) : (∫ η : 𝕋, ‖p η - c • (η : 𝔽)‖ ^ 2 + y η ^ 2 ∂σ) =
      1 + c ^ 2 - 2 * c * F := by
    calc
      _ = ∫ η, (1 + c ^ 2) - 2 * c * T η ∂σ := by
        refine integral_congr_ae (ae_of_all _ fun η => ?_)
        dsimp only [T]
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mem_sphere_zero_iff_norm.mp η.2,
          mul_one, Real.norm_eq_abs, sq_abs]
        linarith only [hu η]
      _ = _ := by
        rw [integral_sub (integrable_const _) (iT.const_mul _), integral_const,
          probReal_univ, one_smul, integral_const_mul]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ∫ η, T η - F ∂σ := by
        refine integral_congr_ae (ae_of_all _ fun η => ?_)
        dsimp only [R, T]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.mp η.2, one_pow, mul_one]
      _ = 0 := by
        rw [integral_sub iT (integrable_const _), integral_const, probReal_univ, one_smul]
        exact sub_self F
  · have hR : Continuous R := hp.sub (continuous_subtype_val.const_smul F)
    have ir : Integrable (fun η : 𝕋 => ‖R η‖ ^ 2) σ :=
      integrable_sphere_of_continuous 5 _ (hR.norm.pow 2)
    have iy : Integrable (fun η : 𝕋 => y η ^ 2) σ :=
      integrable_sphere_of_continuous 5 _ (hy.pow 2)
    have h : (∫ η, ‖R η‖ ^ 2 ∂σ) + (∫ η : 𝕋, y η ^ 2 ∂σ) = 1 + F ^ 2 - 2 * F * F := by
      rw [← integral_add ir iy]
      exact hs F
    linarith only [h]
  · have h := hs 1
    simp only [one_smul] at h
    exact h.trans (by ring)

end HarmonicMap
