module

public import HarmonicMap.SixSphere.SelfWHQ
public import HarmonicMap.SixSphere.SelfXOCoefficients
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The interaction with the strong vector moment

III.4E.2 of `main.tex`. For each angular degree use the norm of
all six strong components. No norm is taken across different
degrees of the weak field.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem wh_vector_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (j : 𝔽) (B : Fin 6 → E) :
    ‖∑ i, j i • B i‖ ≤ ‖j‖ * Real.sqrt (∑ i, ‖B i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖j i‖) (fun i => ‖B i‖)
  rw [← EuclideanSpace.norm_sq_eq j, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- Bound the signed coefficient by the amplitude used before (AW3). -/
theorem self_wh_amplitude (b Y α z : ℝ) (hz : z ^ 2 ≤ 1) (j : 𝔽) :
    let R := selfWRSixR b Y
    let w := 0.69 * b - 3.5 * (Y / 10) + (z ^ 2 - 1 / 7) * (0.45 * b + 1.5 * (Y / 10))
    let Q := 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * z ^ 2) + 0.369 * Real.sqrt R)
    |62.5 * (α * z - w)| * ‖j‖ ≤ Q := by
  intro R w Q
  have hw : |w| ≤ 0.369 * Real.sqrt R := (self_xo_coefficients b Y _ (sq_nonneg z) hz).2.1
  have he : |α * z| = Real.sqrt (α ^ 2 * z ^ 2) := by rw [← mul_pow, Real.sqrt_sq_eq_abs]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 62.5), mul_right_comm]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add he.le hw)) (by positivity)

/-- Both prices for the first line of (4C.5), in the corresponding Hilbert spaces. -/
theorem self_wh_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : Fin 6 → E) (V : E) (j : 𝔽) (c Q : ℝ)
    (hc : |c| * ‖j‖ ≤ Q) (hq : Q ^ 2 ≤ 64) :
    let M := ∑ i, ‖B i‖ ^ 2
    let H := |c * ⟪V, ∑ i, j i • B i⟫|
    H ≤ 2 * M + Q ^ 2 / 8 * ‖V‖ ^ 2 ∧ H ≤ 3.2 * M + 5 * ‖V‖ ^ 2 := by
  intro M H
  have hm : 0 ≤ M := sum_nonneg fun _ _ => sq_nonneg _
  have h : H ≤ Q * Real.sqrt M * ‖V‖ := by
    unfold H
    rw [abs_mul]
    refine le_trans (mul_le_mul_of_nonneg_left
      ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (wh_vector_norm j B) (norm_nonneg V))) (abs_nonneg c)) ?_
    calc
      _ = |c| * ‖j‖ * Real.sqrt M * ‖V‖ := by unfold M; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hy := self_wh_q_young hq (Real.sqrt M) ‖V‖
  rw [Real.sq_sqrt hm] at hy
  exact ⟨h.trans hy.1, h.trans hy.2⟩

end HarmonicMap
