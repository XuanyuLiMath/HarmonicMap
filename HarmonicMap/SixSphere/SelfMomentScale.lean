module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import HarmonicMap.SixSphere.SelfMomentThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalization of the even moments

III.3E.2, `main.tex` lines 13202–13222. Rescaling the two vectors by
the same factor preserves the strict moment budget. The reverse
triangle inequality supplies the scalar estimate needed for (M.3).
-/

public section

namespace HarmonicMap

/-- Normalize the even moments at `g ≥ 5/3`, keeping the spread and odd parameter fixed. -/
theorem self_moment_scale {m p : ℝ} (hm : 0 ≤ m) (hp : p ^ 2 ≤ 17 * m ^ 2)
    (a b : EuclideanSpace ℝ (Fin 6))
    (h : 0.545 * m ^ 2 + 0.09375 * ‖b‖ ^ 2 + 6.45 * ‖a‖ ^ 2 < 0.03394) :
    let v := a + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let β := Real.sqrt ((5 / 3) / g)
    let X := β * ‖b‖
    let V := β * ‖v‖
    5 / 3 ≤ g → 0 < β ∧ β ^ 2 ≤ 1 ∧ 12 * X ^ 2 + 168 * V ^ 2 = 1 ∧
      0.545 * m ^ 2 + 0.09375 * X ^ 2 + 6.45 * (β * ‖a‖) ^ 2 < 0.03394 ∧
      m < 0.232 ∧ p ^ 2 ≤ 17 * m ^ 2 ∧ 10 < 16.70 - 20.1 * m - 37.7 * m ^ 2 := by
  intro v g β X V hg
  have hg₀ : 0 < g := lt_of_lt_of_le (by norm_num) hg
  have hβ : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hsq : β ^ 2 = (5 / 3) / g := Real.sq_sqrt (by positivity)
  have hβ' : β ^ 2 ≤ 1 := hsq.trans_le ((div_le_one hg₀).mpr hg)
  have hEV : 12 * X ^ 2 + 168 * V ^ 2 = 1 := by
    calc
      _ = 3 / 5 * (β ^ 2 * g) := by unfold X V g; ring
      _ = 1 := by rw [hsq, div_mul_cancel₀ _ hg₀.ne']; norm_num
  have hcost : 0.545 * m ^ 2 + 0.09375 * X ^ 2 + 6.45 * (β * ‖a‖) ^ 2 < 0.03394 := by
    unfold X
    linarith only [h, mul_le_mul_of_nonneg_right hβ' (sq_nonneg ‖b‖),
      mul_le_mul_of_nonneg_right hβ' (sq_nonneg ‖a‖)]
  have hY : (V - 0.2 * X) ^ 2 ≤ (β * ‖a‖) ^ 2 := by
    have ht := abs_norm_sub_norm_le v ((0.2 : ℝ) • b)
    rw [show v - (0.2 : ℝ) • b = a from add_sub_cancel_right _ _,
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 0.2)] at ht
    apply sq_le_sq.mpr
    rw [show V - 0.2 * X = β * (‖v‖ - 0.2 * ‖b‖) by unfold V X; ring,
      abs_mul, abs_of_pos hβ, abs_of_nonneg (mul_nonneg hβ.le (norm_nonneg a))]
    exact mul_le_mul_of_nonneg_left ht hβ.le
  exact ⟨hβ, hβ', hEV, hcost, self_moment_three hm hp hEV hY hcost⟩

end HarmonicMap
