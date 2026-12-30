module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar angular bound for the weak interaction

III.4C.1, `main.tex` lines 14603–14625. For degree at least two,
subtract the value at zero and factor the difference. In the first
two degrees only the lowering term contributes.
-/

public section

namespace HarmonicMap

/-- The squared scalar norm of the two angular inputs to (XY2). -/
theorem self_xy_two_scalar (n : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 2.27) :
    let N := (n : ℝ)
    (if 2 ≤ n then N * (N - 1 + u) ^ 2 / ((2 * N + 4) * (N - 1) * (N + 3)) else 0) +
      (N + 4) * (N + 5 - u) ^ 2 / ((2 * N + 4) * (N + 1) * (N + 5)) ≤
      1 + 12 / ((N + 1) * (N + 3)) := by
  intro N
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn]
    have hN : 2 ≤ N := by
      unfold N
      exact_mod_cast hn
    have h₀ : 0 < N := by linarith only [hN]
    have h₁ : 0 < N - 1 := by linarith only [hN]
    have hd : 2 / ((N - 1) * (N + 5)) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hN, sq_nonneg (N - 2)]
    have hc : -6 + u * (1 + 2 / ((N - 1) * (N + 5))) ≤ 0 := by
      linarith only [hu', mul_le_mul_of_nonneg_left hd hu]
    apply sub_nonpos.mp
    calc
      _ = u / ((N + 1) * (N + 3)) * (-6 + u * (1 + 2 / ((N - 1) * (N + 5)))) := by
        field_simp
        ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
  · rw [ite_eq_right hn]
    unfold N
    have hn' : n ≤ 1 := Nat.le_of_lt_succ (lt_of_not_ge hn)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn' with rfl | rfl
    · norm_num
      linarith only [hu, mul_le_mul_of_nonneg_right hu' hu]
    · norm_num
      linarith only [hu, mul_le_mul_of_nonneg_right hu' hu]

end HarmonicMap
