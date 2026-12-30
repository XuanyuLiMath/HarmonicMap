module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric and skew interactions at a fixed angular point

III.5B.2 of `main.tex`. A scaled reflection controls the symmetric
product, and the component orthogonal to the unit vector controls
the skew pairing.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symmetric interaction is controlled by the two coefficient norms. -/
theorem self_ht_symmetric (w J M b : E) (hw : ‖w‖ = 1) :
    |(1 / 2 : ℝ) * ⟪w, J⟫ * ‖b‖ ^ 2 + ⟪w, b⟫ * ⟪M, b⟫| ≤
      (‖J + M‖ + ‖M‖) / 2 * ‖b‖ ^ 2 := by
  let R := (2 * ⟪w, b⟫) • b - ‖b‖ ^ 2 • w
  have hr : ‖R‖ = ‖b‖ ^ 2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
    simp only [R, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm b w, hw]
    ring
  have he : (1 / 2 : ℝ) * ⟪w, J⟫ * ‖b‖ ^ 2 + ⟪w, b⟫ * ⟪M, b⟫ =
      (⟪w, J + M⟫ * ‖b‖ ^ 2 + ⟪M, R⟫) / 2 := by
    unfold R
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm M w]
    ring
  have hj := abs_real_inner_le_norm w (J + M)
  have hm := abs_real_inner_le_norm M R
  rw [hw, one_mul] at hj
  rw [hr] at hm
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht := abs_add_le (⟪w, J + M⟫ * ‖b‖ ^ 2) ⟪M, R⟫
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖b‖)] at ht
  linarith only [ht, hm, mul_le_mul_of_nonneg_right hj (sq_nonneg ‖b‖)]

/-- The alternating interaction with the radial derivative has constant one. -/
theorem self_ht_skew (w d b B : E) (hw : ‖w‖ = 1) :
    |⟪d, B⟫ * ⟪w, b⟫ - ⟪w, B⟫ * ⟪d, b⟫| ≤ ‖d‖ * ‖b‖ * ‖B‖ := by
  let v := ⟪w, b⟫ • d - ⟪d, b⟫ • w
  have hv : ‖v‖ ≤ ‖d‖ * ‖b‖ := by
    have hc := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm d (b - ⟪w, b⟫ • w)) 2
    rw [sq_abs, inner_sub_right, real_inner_smul_right, mul_pow, norm_sub_sq_real,
      real_inner_smul_right, real_inner_comm w b, norm_smul, hw, mul_one,
      Real.norm_eq_abs, sq_abs] at hc
    apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    simp only [v, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, hw]
    linarith only [hc, sq_nonneg (⟪w, b⟫ * ⟪d, w⟫)]
  have he : ⟪d, B⟫ * ⟪w, b⟫ - ⟪w, B⟫ * ⟪d, b⟫ = ⟪v, B⟫ := by
    unfold v
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    ring
  rw [he]
  exact (abs_real_inner_le_norm v B).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg B))

end HarmonicMap
