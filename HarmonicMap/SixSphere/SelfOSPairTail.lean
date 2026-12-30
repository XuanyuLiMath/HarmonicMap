module

public import HarmonicMap.SixSphere.SelfOSParseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The pairing in angular degrees at least three

III.4G.4 and III.5B.1 of `main.tex`. The bound (5B.1) charges
each parity equally for the high degrees in (4G.1).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- The mixed tail costs at most 2.13 times the sum of the two tail masses. -/
theorem self_os_pair_tail {b c : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η)
    (hc : Continuous fun η : 𝕋 => c η) {δ z : ℝ} (hd : |δ| ≤ 2.13) (hz : |z| ≤ 1) :
    let B := fun n k => harmonicProj 5 n (fun η : 𝕋 => b η k)
    let C := fun n k => harmonicProj 5 n (fun η : 𝕋 => c η k)
    let X := fun n => ∑ k, ‖B n k‖ ^ 2
    let Y := fun n => ∑ k, ‖C n k‖ ^ 2
    let J := fun n => ∑ k, ⟪B n k, C n k⟫
    |2 * δ * z * (∑' i : ℕ, J (i + 3))| ≤
      2.13 * ((∑' i : ℕ, X (i + 3)) + ∑' i : ℕ, Y (i + 3)) := by
  intro B C X Y J
  have hx : Summable (fun i : ℕ => X (i + 3)) := by
    simpa only [X, B, real_inner_self_eq_norm_sq] using
      (summable_nat_add_iff 2).mpr (self_os_parseval hb hb).summable
  have hy : Summable (fun i : ℕ => Y (i + 3)) := by
    simpa only [Y, C, real_inner_self_eq_norm_sq] using
      (summable_nat_add_iff 2).mpr (self_os_parseval hc hc).summable
  have hj : Summable (fun i : ℕ => J (i + 3)) :=
    (summable_nat_add_iff 2).mpr (self_os_parseval hb hc).summable
  have h (n : ℕ) : 2 * ‖J n‖ ≤ X n + Y n := by
    unfold J X Y
    rw [Real.norm_eq_abs, ← sum_add_distrib]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun k _ => ?_
    linarith only [abs_real_inner_le_norm (B n k) (C n k), sq_nonneg (‖B n k‖ - ‖C n k‖)]
  have hs := hasSum_le (fun i => h (i + 3)) (hj.norm.hasSum.mul_left 2)
    (hx.hasSum.add hy.hasSum)
  have ht := (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hj.norm)
    (by norm_num : (0 : ℝ) ≤ 2)).trans hs
  rw [Real.norm_eq_abs] at ht
  have hm : |2 * δ * z| ≤ 2.13 * 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hd, mul_le_mul_of_nonneg_left hz (abs_nonneg δ)]
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

end HarmonicMap
