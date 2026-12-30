module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparison of the strong moment ratio and the shifted energy

III.4A.5 and III.7A.1, `main.tex` (WH19) and (FR4). Express both
forms in the quadratic moment and shifted mean. Each comparison
follows by subtracting a multiple of one squared norm.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The moment ratio and both bounds on the linear combination j in (FR4). -/
theorem self_gp_ratio {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b μ : E) :
    let r := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖μ‖ ^ 2) / 0.03857
    let v := μ + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    0.114 * g ≤ r ∧ r ≤ 1.03 * g ∧ ‖j‖ ^ 2 ≤ 0.11030 * r ∧ ‖j‖ ^ 2 ≤ 0.092 * g := by
  intro r v g j
  have hr : 0.03857 * r = 0.41 * ‖b‖ ^ 2 + 6.5 * ‖v‖ ^ 2 - 2.6 * ⟪b, v⟫ := by
    have hμ : μ = v - (0.2 : ℝ) • b := (add_sub_cancel_right _ _).symm
    unfold r
    rw [hμ, norm_sub_sq_real, real_inner_smul_right, real_inner_comm v b,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h (p q : ℝ) :
      0 ≤ p ^ 2 * ‖b‖ ^ 2 + 2 * p * q * ⟪b, v⟫ + q ^ 2 * ‖v‖ ^ 2 := by
    have hs := sq_nonneg ‖p • b + q • v‖
    simp only [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
    linarith only [hs]
  unfold g j
  rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  have hb := sq_nonneg ‖b‖
  have hv := sq_nonneg ‖v‖
  exact ⟨by linarith only [hr, hb, hv, h 19 (-77)],
    by linarith only [hr, hb, hv, h 2 7],
    by linarith only [hr, hb, hv, h 12 (-11)],
    by linarith only [hb, hv, h 9 22]⟩

end HarmonicMap
