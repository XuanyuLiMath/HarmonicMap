module

public import HarmonicMap.Defs.SelfMomentTwo
import HarmonicMap.SixSphere.ReductionRows

/-!
# The even rescaling in the adjacent-degree estimate

III.3E.2 and III.3E.5, `main.tex` lines 13203–13209 and 13373–13411.
Scaling only the even modes by β multiplies their energy by β²
and preserves the odd tail used in (M.9).
-/

public section

namespace HarmonicMap

/-- The normalized masses remain summable with the exact two parity weights. -/
theorem self_moment_nine_contract {n : ℕ → ℝ} {β : ℝ} (hβ : β ^ 2 ≤ 1)
    (hn : ∀ k, 0 ≤ n k) (hs : Summable fun k => sphericalEigenvalue 6 k * n k) (m : ℝ) :
    let N := fun k => if Even k then β ^ 2 * n k else n k
    (∀ k, 0 ≤ N k) ∧ (Summable fun k => sphericalEigenvalue 6 k * N k) ∧
      selfMomentTail m N = β ^ 2 * selfMomentTail m n ∧
      (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * N (2 * i + 7)) =
        ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7) := by
  intro N
  have hN (k) : 0 ≤ N k := by
    unfold N
    split
    · exact mul_nonneg (sq_nonneg β) (hn k)
    · exact hn k
  have hle (k) : N k ≤ n k := by
    unfold N
    split
    · exact mul_le_of_le_one_left (hn k) hβ
    · exact le_rfl
  refine ⟨hN, Summable.of_nonneg_of_le (fun k => mul_nonneg (eig6_nonneg k) (hN k))
    (fun k => mul_le_mul_of_nonneg_left (hle k) (eig6_nonneg k)) hs, ?_, ?_⟩
  · have h₄ : N 4 = β ^ 2 * n 4 := ite_eq_left (show Even 4 from ⟨2, rfl⟩)
    have he (i : ℕ) : N (2 * i + 6) = β ^ 2 * n (2 * i + 6) :=
      ite_eq_left (show Even (2 * i + 6) from ⟨i + 3, by omega⟩)
    have ht : (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 6) * N (2 * i + 6)) =
        β ^ 2 * ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 6) * n (2 * i + 6) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [he, mul_left_comm]
    unfold selfMomentTail
    rw [h₄, ht, mul_add, mul_left_comm (17.5 + 6 * m) (β ^ 2), mul_left_comm 0.757 (β ^ 2)]
  · refine tsum_congr fun i => ?_
    have ho : ¬ Even (2 * i + 7) := by
      rintro ⟨j, hj⟩
      omega
    rw [show N (2 * i + 7) = n (2 * i + 7) from ite_eq_right ho]

end HarmonicMap
