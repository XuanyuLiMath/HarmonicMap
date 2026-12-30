module

public import HarmonicMap.Defs.SixSphere
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonalization of the strong correction cost

III.2B.2, `main.tex` lines 11048–11072. Use the matched bases on the
source and target to combine the two squared norms and the mixed moment.
The coefficient bound is needed only on the first six axes.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- Sum the six scalar inequalities with the squared coordinates of the strong vector. -/
theorem self_jc_diagonal (A : 𝔼 →L[ℝ] 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α : Fin 7 → ℝ) (hA : ∀ i, A (e i) = α i • f i)
    (hA' : ∀ i, A.adjoint (f i) = α i • e i)
    (c j : 𝔼) (hc : ⟪e (Fin.last 6), c⟫ = (0 : ℝ))
    (hj : ∀ i, ⟪f i, j⟫ = (⟪e i, c⟫ : ℝ)) (C : ℝ)
    (hC : ∀ i : Fin 6, C + 5.725 * α i.castSucc ^ 2 - (76.25 / 7) * α i.castSucc ≤ 9.14) :
    ‖j‖ ^ 2 = ‖c‖ ^ 2 ∧ ‖A.adjoint j‖ ^ 2 = ‖A c‖ ^ 2 ∧
      C * ‖c‖ ^ 2 + 5.725 * ‖A c‖ ^ 2 - 76.25 * ⟪j, A c⟫ / 7 ≤ 9.14 * ‖c‖ ^ 2 := by
  have he (i : Fin 7) : ⟪f i, A c⟫ = α i * ⟪e i, c⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hA', real_inner_smul_left]
  have hf (i : Fin 7) : ⟪e i, A.adjoint j⟫ = α i * ⟪e i, c⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_right, hA, real_inner_smul_left, hj]
  refine ⟨?_, ?_, ?_⟩
  · rw [← f.sum_sq_inner_right, ← e.sum_sq_inner_right c]
    simp only [hj]
  · rw [← e.sum_sq_inner_right, ← f.sum_sq_inner_right (A c)]
    simp only [he, hf]
  · rw [← e.sum_sq_inner_right c, ← f.sum_sq_inner_right (A c),
      ← f.sum_inner_mul_inner j (A c), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [he, real_inner_comm (f i) j, hj]
    induction i using Fin.lastCases with
    | last => rw [hc]; norm_num
    | cast i =>
      have h := mul_le_mul_of_nonneg_right (hC i) (sq_nonneg (⟪e i.castSucc, c⟫ : ℝ))
      linarith only [h]

end HarmonicMap
