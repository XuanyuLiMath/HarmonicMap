module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A skew row in the angular-linear quadratic

III.3C.3, `main.tex` lines 12534–12580. Since row i is zero, deleting
column i preserves the pairing with the transpose. The saved column
norm pays for its contribution to the lower projection.
-/

open Finset

public section

namespace HarmonicMap

private theorem even_skew_transpose (R : Fin 6 → Fin 6 → ℝ) (i : Fin 6)
    (hz : ∀ k, R i k = 0) :
    (∑ j, ∑ k, R j k * R k j) + (∑ j, R j i ^ 2) ≤ ∑ j, ∑ k, R j k ^ 2 := by
  let A := fun j k => if k = i then 0 else R j k
  have he (j k) : R j k * R k j = A j k * A k j := by
    by_cases hj : j = i
    · simp [A, hj, hz]
    by_cases hk : k = i
    · simp [A, hk, hz]
    simp [A, hj, hk]
  have hn (j) : (∑ k, A j k ^ 2) + R j i ^ 2 = ∑ k, R j k ^ 2 := by
    rw [← sum_erase_add univ (fun k => A j k ^ 2) (mem_univ i),
      ← sum_erase_add univ (fun k => R j k ^ 2) (mem_univ i)]
    have h₀ : A j i = 0 := by simp [A]
    rw [h₀, zero_pow (by decide), add_zero]
    refine congrArg (· + R j i ^ 2) (sum_congr rfl fun k hk => ?_)
    rw [show A j k = R j k from ite_eq_right (mem_erase.mp hk).1]
  have hc : 2 * (∑ j, ∑ k, A j k * A k j) ≤
      (∑ j, ∑ k, A j k ^ 2) + ∑ j, ∑ k, A k j ^ 2 := by
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => sum_le_sum fun k _ => by
      linarith only [sq_nonneg (A j k - A k j)]
  rw [sum_comm (f := fun j k => A k j ^ 2)] at hc
  have hsum : (∑ j, ((∑ k, A j k ^ 2) + R j i ^ 2)) = ∑ j, ∑ k, R j k ^ 2 :=
    sum_congr rfl fun j _ => hn j
  rw [sum_add_distrib] at hsum
  simp only [he]
  linarith only [hc, hsum]

/-- The two projection estimates imply the per-row raising bound in (RE9). -/
theorem self_even_skew_scalar (R : Fin 6 → Fin 6 → ℝ) (i : Fin 6)
    (hz : ∀ k, R i k = 0) {u p z : ℝ} :
    let t := ∑ j, R j j
    let N := ∑ j, ∑ k, R j k ^ 2
    11 * u = 2 * (N + (∑ j, ∑ k, R j k * R k j) - 2 / 9 * t ^ 2) →
    p ≤ 2 / 121 * ((∑ j, R j i ^ 2) + 4 / 81 * t ^ 2) →
    13 * z = u + 9 * p → z ≤ 4 / 143 * N := by
  intro t N hu hp hproj
  have hn : 0 ≤ ∑ j, R j i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold N at hu ⊢
  linarith only [hu, hp, hproj, hn, sq_nonneg t, even_skew_transpose R i hz]

end HarmonicMap
