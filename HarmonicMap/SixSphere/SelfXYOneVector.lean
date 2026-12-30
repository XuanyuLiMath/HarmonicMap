module

public import HarmonicMap.Sphere.Moments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vector averages in the weak angular interaction

III.4C.1, `main.tex` lines 14643–14675. The squared norm of the
angular mean is bounded by the mass of the field. Its linear
pairings and the first two sphere moments determine the mean
of the three undifferentiated terms in (XY1).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The two vector mass estimates and the angular average of the base terms. -/
theorem self_xy_one_vector (j : 𝔽) {B : 𝔽 → 𝔽} (hB : Continuous fun η : 𝕋 => B η)
    (L D k : ℝ) :
    let F := ∫ η : 𝕋, B η ∂σ
    let N := ∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ
    ‖F‖ ^ 2 ≤ N ∧ (∫ η : 𝕋, ⟪B η, j⟫ ^ 2 ∂σ) ≤ N * ‖j‖ ^ 2 ∧
      (∫ η : 𝕋, L * ⟪(η : 𝔽), j⟫ + D * ⟪(η : 𝔽), j⟫ * ⟪(η : 𝔽), F⟫ +
        (-k) * ⟪B η, j⟫ ∂σ) = (D - 6 * k) / 6 * ⟪F, j⟫ := by
  intro F N
  have ib := integrable_sphere_of_continuous 5 _ hB
  have iN : Integrable (fun η : 𝕋 => ‖B η‖ ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (hB.norm.pow 2)
  have hF (v : 𝔽) : (∫ η : 𝕋, ⟪B η, v⟫ ∂σ) = ⟪F, v⟫ := by
    rw [real_inner_comm v F, show F = ∫ η : 𝕋, B η ∂σ from rfl, ← integral_inner ib]
    exact integral_congr_ae (ae_of_all _ fun η => real_inner_comm v (B η))
  refine ⟨?_, ?_, ?_⟩
  · have hs : (∫ η : 𝕋, 2 * ⟪B η, F⟫ ∂σ) ≤ ∫ η : 𝕋, ‖B η‖ ^ 2 + ‖F‖ ^ 2 ∂σ := by
      refine integral_mono ((ib.inner_const (𝕜 := ℝ) F).const_mul 2)
        (iN.add (integrable_const _)) fun η => ?_
      have h := sq_nonneg ‖B η - F‖
      rw [norm_sub_sq_real] at h
      dsimp only
      linarith only [h]
    rw [integral_const_mul, hF, real_inner_self_eq_norm_sq,
      integral_add iN (integrable_const _), integral_const, probReal_univ, one_smul] at hs
    unfold N
    linarith only [hs]
  · have ij : Integrable (fun η : 𝕋 => ⟪B η, j⟫ ^ 2) σ :=
      integrable_sphere_of_continuous 5 _ ((hB.inner continuous_const).pow 2)
    unfold N
    rw [← integral_mul_const]
    refine integral_mono ij (iN.mul_const _) fun η => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (B η) j) 2
    rwa [sq_abs, mul_pow] at h
  · have ij : Integrable (fun η : 𝕋 => L * ⟪(η : 𝔽), j⟫) σ :=
      integrable_sphere_of_continuous 5 _ (continuous_const.mul
        (continuous_subtype_val.inner continuous_const))
    have id : Integrable (fun η : 𝕋 => D * ⟪(η : 𝔽), j⟫ * ⟪(η : 𝔽), F⟫) σ :=
      integrable_sphere_of_continuous 5 _
        ((continuous_const.mul (continuous_subtype_val.inner continuous_const)).mul
          (continuous_subtype_val.inner continuous_const))
    have ik : Integrable (fun η : 𝕋 => (-k) * ⟪B η, j⟫) σ :=
      (ib.inner_const (𝕜 := ℝ) j).const_mul (-k)
    have hsum := integral_add (ij.add id) ik
    simp only [Pi.add_apply] at hsum
    rw [hsum, integral_add ij id, integral_const_mul, sphere_inner_mean_zero,
      integral_const_mul, hF]
    simp only [mul_assoc, integral_const_mul, sphere_inner_moment, real_inner_comm F j]
    push_cast
    ring

end HarmonicMap
