module

public import HarmonicMap.SixSphere.SelfMHGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strong mean estimates in (FR4)

III.7A.1 of `main.tex`. The same signed product controls
the moment ratio and the two estimates for the vector j.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The two identities and the four vector bounds in (FR4). -/
theorem self_mh_vectors {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b m : E) :
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let r := (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857
    0.03857 * r = 0.41 * ‖b‖ ^ 2 + 6.5 * ‖v‖ ^ 2 - 2.6 * ⟪b, v⟫ ∧
      0.03857 * r = 0.0205 * g + 0.76 * ‖v‖ ^ 2 - 2.6 * ⟪b, v⟫ ∧
      0.114 * g ≤ r ∧ r ≤ 1.03 * g ∧ ‖j‖ ^ 2 ≤ 0.11030 * r ∧ ‖j‖ ^ 2 ≤ 0.092 * g := by
  intro v j g r
  have he : 0.03857 * r = 0.41 * ‖b‖ ^ 2 + 6.5 * ‖v‖ ^ 2 - 2.6 * ⟪b, v⟫ := by
    unfold r v
    rw [norm_add_sq_real, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm m b, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨he, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]
    unfold g
    ring
  · unfold g
    linarith only [he, self_mh_gram b v 0.3220604 (-1.3) 5.2688456 (by norm_num) (by norm_num)]
  · unfold g
    linarith only [he, self_mh_gram b v 0.384542 1.3 4.623588 (by norm_num) (by norm_num)]
  · have hj : j = (-(0.11 : ℝ)) • b - (4.25 : ℝ) • m := by unfold j v; module
    rw [hj, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    unfold r
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by norm_num)).mpr
    linarith only [self_mh_gram b m 0.016078303 (-0.018031475) 0.020279375
      (by norm_num) (by norm_num)]
  · unfold j g
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    linarith only [self_mh_gram b v 1.2924 3.145 7.6975 (by norm_num) (by norm_num)]

end HarmonicMap
