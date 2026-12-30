module

public import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Angular parity of the two base terms

III.4C.1, `main.tex` lines 14643–14651. The mixed term in the
square is odd. Bound the factor in direction j only in the square
of the second term and integrate both quadratic terms exactly.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The two angular terms in the base estimate for (XY1) are orthogonal. -/
theorem self_xy_one_parity (j F : 𝔽) (L D : ℝ) :
    (∫ η : 𝕋, (L * ⟪(η : 𝔽), j⟫ + D * ⟪(η : 𝔽), j⟫ * ⟪(η : 𝔽), F⟫) ^ 2 ∂σ) ≤
      (L ^ 2 + D ^ 2 * ‖F‖ ^ 2) / 6 * ‖j‖ ^ 2 := by
  let J := fun η : 𝕋 => (⟪(η : 𝔽), j⟫ : ℝ)
  let G := fun η : 𝕋 => (⟪(η : 𝔽), F⟫ : ℝ)
  have cj : Continuous J := continuous_subtype_val.inner continuous_const
  have cg : Continuous G := continuous_subtype_val.inner continuous_const
  have hs (v : 𝔽) : (∫ η : 𝕋, ⟪(η : 𝔽), v⟫ ^ 2 ∂σ) = ‖v‖ ^ 2 / 6 := by
    simp only [sq, sphere_inner_moment, real_inner_self_eq_norm_sq]
    norm_num
  have ho : (∫ η, J η ^ 2 * G η ∂σ) = 0 := by
    refine sphere_integral_eq_zero_of_odd (d := 5) (f := fun x => ⟪x, j⟫ ^ 2 * ⟪x, F⟫) ?_
    intro x
    rw [inner_neg_left, inner_neg_left, neg_sq, mul_neg]
  have i₁ : Integrable (fun η => L ^ 2 * J η ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_const.mul (cj.pow 2))
  have i₂ : Integrable (fun η => (D ^ 2 * ‖j‖ ^ 2) * G η ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_const.mul (cg.pow 2))
  have i₃ : Integrable (fun η => 2 * L * D * (J η ^ 2 * G η)) σ :=
    integrable_sphere_of_continuous 5 _ (continuous_const.mul ((cj.pow 2).mul cg))
  have i₄ : Integrable (fun η => (L * J η + D * J η * G η) ^ 2) σ :=
    integrable_sphere_of_continuous 5 _
      (((continuous_const.mul cj).add ((continuous_const.mul cj).mul cg)).pow 2)
  calc
    _ ≤ ∫ η, L ^ 2 * J η ^ 2 + (D ^ 2 * ‖j‖ ^ 2) * G η ^ 2 +
        2 * L * D * (J η ^ 2 * G η) ∂σ := by
      refine integral_mono i₄ ((i₁.add i₂).add i₃) fun η => ?_
      have hj : |J η| ≤ ‖j‖ := by
        refine (abs_real_inner_le_norm (η : 𝔽) j).trans ?_
        rw [mem_sphere_zero_iff_norm.mp η.2, one_mul]
      have h := pow_le_pow_left₀ (abs_nonneg _) hj 2
      rw [sq_abs] at h
      dsimp only
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (D * G η))]
    _ = _ := by
      have i₅ : Integrable (fun η => L ^ 2 * J η ^ 2 + (D ^ 2 * ‖j‖ ^ 2) * G η ^ 2) σ :=
        i₁.add i₂
      rw [integral_add i₅ i₃, integral_add i₁ i₂]
      simp only [integral_const_mul, ho]
      unfold J G
      rw [hs, hs]
      ring

end HarmonicMap
