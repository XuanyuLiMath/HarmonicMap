module

public import HarmonicMap.Sphere.Measure
import HarmonicMap.SixSphere.SelfAdjacentLinear
import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vector coordinates of the degree-two angular field

III.2C.1, `main.tex` lines 11249–11268. The quadratic field associated
with a vector is isometric in the angular mean square. Its pairing with
a field recovers the vector from the mean and first contraction moment.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The vector parametrization of the lower degree-two mode preserves squared norms. -/
theorem self_mode_vector (Y : 𝔽) :
    let H := fun w : 𝔽 => (Real.sqrt 5)⁻¹ • ((6 * ⟪w, Y⟫) • w - Y)
    (∫ η : 𝕋, ‖H η‖ ^ 2 ∂σ) = ‖Y‖ ^ 2 := by
  intro H
  have hp (η : 𝕋) : ‖H η‖ ^ 2 =
      (24 * (⟪(η : 𝔽), Y⟫ * ⟪(η : 𝔽), Y⟫) + ‖Y‖ ^ 2) / 5 := by
    simp only [H, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), norm_sub_sq_real, real_inner_smul_left,
      mem_sphere_zero_iff_norm.mp η.2]
    ring
  have hi : Integrable (fun η : 𝕋 => 24 * (⟪(η : 𝔽), Y⟫ * ⟪(η : 𝔽), Y⟫)) σ := by
    have hc : Continuous fun η : 𝕋 => (⟪(η : 𝔽), Y⟫ : ℝ) :=
      continuous_subtype_val.inner continuous_const
    exact integrable_sphere_of_continuous 5 _ (continuous_const.mul (hc.mul hc))
  rw [integral_congr_ae (Filter.Eventually.of_forall hp), integral_div,
    integral_add hi (integrable_const _), integral_const_mul, sphere_inner_moment,
    real_inner_self_eq_norm_sq, integral_const, probReal_univ, one_smul, Nat.cast_ofNat]
  ring

/-- The first contraction moment gives the coefficient dual to the degree-two vector mode. -/
theorem self_mode_vector_dual {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) (Z : 𝔽) :
    let F := ∫ η : 𝕋, b η ∂σ
    let G := ∫ η : 𝕋, (⟪(η : 𝔽), b η⟫ : ℝ) • (η : 𝔽) ∂σ
    let Y := (Real.sqrt 5)⁻¹ • ((6 : ℝ) • G - F)
    let H := fun w : 𝔽 => (Real.sqrt 5)⁻¹ • ((6 * ⟪w, Z⟫) • w - Z)
    (6 : ℝ) • G = F + Real.sqrt 5 • Y ∧
      (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) = ⟪Y, Z⟫ := by
  intro F G Y H
  constructor
  · have h : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)).ne'
    rw [show Y = (Real.sqrt 5)⁻¹ • ((6 : ℝ) • G - F) from rfl,
      smul_inv_smul₀ h, add_comm F, sub_add_cancel]
  · have hp (η : 𝕋) : ⟪b η, H η⟫ = (Real.sqrt 5)⁻¹ * (0 * ⟪b η, Z⟫ +
        (⟪b η, -Z⟫ + ⟪(η : 𝔽), (6 : ℝ) • Z⟫ * ⟪(η : 𝔽), b η⟫)) := by
      simp only [H, real_inner_smul_right, inner_sub_right, inner_neg_right,
        real_inner_comm (b η) (η : 𝔽)]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hp), integral_const_mul,
      (self_adjacent_linear hb Z (-Z) ((6 : ℝ) • Z) 0).2]
    simp only [Y, G, F, real_inner_smul_right, inner_neg_right, real_inner_smul_left,
      inner_sub_left]
    ring

end HarmonicMap
