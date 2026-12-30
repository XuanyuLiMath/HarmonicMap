module

public import HarmonicMap.Sphere.Moments
import HarmonicMap.Analysis.IntegralCauchySchwarz
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The last angular term of the seventh column

III.4C.1, `main.tex` lines 14643–14675. For the full field use the
pointwise bound on the coordinate along j. For the angular mean,
Cauchy–Schwarz keeps the second moment of that coordinate.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Squared norm and squared mean of the last angular term in (XY1). -/
theorem self_xy_one_last (j : 𝔽) {V : 𝔽 → 𝔽} (hV : Continuous fun η : 𝕋 => V η)
    {t : ℝ} (ht : |t| ≤ 3.3) :
    let G := ∫ η : 𝕋, ‖V η‖ ^ 2 ∂σ
    let A := fun η : 𝕋 => t * ⟪(η : 𝔽), j⟫ * ⟪(η : 𝔽), V η⟫
    (∫ η : 𝕋, (A η) ^ 2 ∂σ) ≤ 3.3 ^ 2 * G * ‖j‖ ^ 2 ∧
      (∫ η : 𝕋, A η ∂σ) ^ 2 ≤ 3.3 ^ 2 / 6 * G * ‖j‖ ^ 2 := by
  intro G A
  let J := fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ)
  have cj : Continuous J := continuous_subtype_val.inner continuous_const
  have ca : Continuous A := (continuous_const.mul cj).mul (continuous_subtype_val.inner hV)
  have iv : Integrable (fun η : 𝕋 => ‖V η‖ ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (hV.norm.pow 2)
  have hc (η : 𝕋) (v : 𝔽) : ⟪(η : 𝔽), v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
    have h := abs_real_inner_le_norm (η : 𝔽) v
    rw [mem_sphere_zero_iff_norm.mp η.2, one_mul] at h
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have ht₂ : t ^ 2 ≤ 3.3 ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hp (η : 𝕋) : A η ^ 2 ≤ 3.3 ^ 2 * J η ^ 2 * ‖V η‖ ^ 2 := by
    unfold A J
    rw [mul_pow, mul_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ht₂ (sq_nonneg _)) (hc η (V η))
      (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  constructor
  · calc
      _ ≤ ∫ η : 𝕋, (3.3 ^ 2 * ‖j‖ ^ 2) * ‖V η‖ ^ 2 ∂σ := by
        refine integral_mono (integrable_sphere_of_continuous 5 _ (ca.pow 2))
          (iv.const_mul _) fun η => (hp η).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc η j) (sq_nonneg _))
          (sq_nonneg _)
      _ = _ := by rw [integral_const_mul]; unfold G; ring
  · have ij : Integrable (fun η => 3.3 ^ 2 * J η ^ 2) σ :=
      integrable_sphere_of_continuous 5 _ (continuous_const.mul (cj.pow 2))
    have hj : (∫ η : 𝕋, J η ^ 2 ∂σ) = ‖j‖ ^ 2 / 6 := by
      simp only [J, sq, sphere_inner_moment, real_inner_self_eq_norm_sq]
      norm_num
    refine (sq_integral_le_of_sq_le (integrable_sphere_of_continuous 5 _ ca) ij iv
      (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ => sq_nonneg _) hp).trans_eq ?_
    rw [integral_const_mul, hj]
    unfold G
    ring

end HarmonicMap
