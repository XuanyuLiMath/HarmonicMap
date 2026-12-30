module

public import HarmonicMap.Defs.SelfME
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Low mean and direction costs in the final inequality

III.7D.4 of `main.tex`. Expand the mean and the shifted direction
using the signed scalar product of the two strong input vectors.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The cost of retaining the trace column in (6B.6). -/
theorem self_of_factor (b v m : 𝔽) (hm : v = m + (0.2 : ℝ) • b) {C : ℝ} (hc : 0 ≤ C) :
    selfMEFactor 1.5 C 0.16 0 0 * (‖m‖ ^ 2 + 3 / 16 * ‖b‖ ^ 2) ≤
      0.017067 * C * (0.2275 * ‖b‖ ^ 2 - 0.4 * ⟪b, v⟫ + ‖v‖ ^ 2) := by
  have h : 0.2275 * ‖b‖ ^ 2 - 0.4 * ⟪b, v⟫ + ‖v‖ ^ 2 = ‖m‖ ^ 2 + 3 / 16 * ‖b‖ ^ 2 := by
    rw [hm, norm_add_sq_real, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm b m]
    ring
  rw [h, mul_comm (0.017067 : ℝ) C]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold selfMEFactor
  apply mul_le_mul_of_nonneg_left _ hc
  norm_num

/-- The squared direction and the signed pairing in the coefficient of the weak mass. -/
theorem self_of_j (b v : 𝔽) :
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    ‖j‖ ^ 2 = 0.5476 * ‖b‖ ^ 2 - 6.29 * ⟪b, v⟫ + 18.0625 * ‖v‖ ^ 2 ∧
    ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ = 0.444 * ‖b‖ ^ 2 - 1.07 * ⟪b, v⟫ - 8.5 * ‖v‖ ^ 2 := by
  intro j
  simp only [j, norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inner_sub_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm v b]
  constructor <;> ring

end HarmonicMap
