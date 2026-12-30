module

public import HarmonicMap.SixSphere.SelfAngularMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-!
# Weighted means of the first angular mode

III.2A.1, `main.tex` lines 10468–10499. Taking the normalized trace
removes the common offset from the centered first moment. The remaining
diagonal matrix contributes only to the symmetric part.
-/

open Finset Matrix MeasureTheory

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The weighted means of the scalar, symmetric and skew parts in the matched frame. -/
theorem self_angular_matrix_mean {ν : Measure ℝ} {r : ℝ → ℝ} {M : ℝ → 𝕄}
    {α : Fin 6 → ℝ} {R : ℝ}
    (hi : ∀ i j, Integrable (fun z => r z * M z i j) ν)
    (he : ∀ i j, (∫ z, r z * M z i j ∂ν) = if i = j then 6 * α i / 7 - R else 0) :
    let t := fun z => (M z).trace / 6
    let K := fun z => M z - t z • (1 : 𝕄)
    let S := fun z => (2 * Real.sqrt 6)⁻¹ • (K z + (K z)ᵀ)
    let N := fun z => (2 * Real.sqrt 6)⁻¹ • (K z - (K z)ᵀ)
    let m := (∑ i, α i) / 6
    Integrable (fun z => r z * t z) ν ∧
      (∫ z, r z * t z ∂ν) = (∑ i, α i) / 7 - R ∧
      ∀ i j, Integrable (fun z => r z * S z i j) ν ∧
        Integrable (fun z => r z * N z i j) ν ∧
        (∫ z, r z * S z i j ∂ν) =
          (if i = j then Real.sqrt 6 / 7 * (α i - m) else 0) ∧
        (∫ z, r z * N z i j ∂ν) = 0 := by
  intro t K S N m
  have ht (z : ℝ) : r z * t z = (∑ i, r z * M z i i) / 6 := by
    simp only [t, Matrix.trace, Matrix.diag_apply, ← mul_div_assoc, mul_sum]
  have hit : Integrable (fun z => r z * t z) ν := by
    simp_rw [ht]
    exact (integrable_finsetSum _ fun i _ => hi i i).div_const 6
  have hmt : (∫ z, r z * t z ∂ν) = (∑ i, α i) / 7 - R := by
    simp_rw [ht]
    rw [integral_div, integral_finsetSum _ fun i _ => hi i i]
    simp only [he, ite_true, sum_sub_distrib, ← sum_div, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hk (i j : Fin 6) (z : ℝ) :
      r z * K z i j = r z * M z i j - r z * t z * (1 : 𝕄) i j := by
    rw [show K z = M z - t z • (1 : 𝕄) from rfl, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, mul_sub, mul_assoc]
  have hik (i j : Fin 6) : Integrable (fun z => r z * K z i j) ν := by
    simp_rw [hk]
    exact (hi i j).sub (hit.mul_const _)
  have hmk (i j : Fin 6) :
      (∫ z, r z * K z i j ∂ν) = if i = j then 6 / 7 * (α i - m) else 0 := by
    simp_rw [hk]
    rw [integral_sub (hi i j) (hit.mul_const _), integral_mul_const, he, hmt, Matrix.one_apply]
    split
    · unfold m
      ring
    · rw [mul_zero, sub_zero]
  refine ⟨hit, hmt, fun i j => ?_⟩
  have hs (z : ℝ) : r z * S z i j =
      (2 * Real.sqrt 6)⁻¹ * (r z * K z i j + r z * K z j i) := by
    simp only [S, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [mul_left_comm, mul_add]
  have hn (z : ℝ) : r z * N z i j =
      (2 * Real.sqrt 6)⁻¹ * (r z * K z i j - r z * K z j i) := by
    simp only [N, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [mul_left_comm, mul_sub]
  simp_rw [hs, hn]
  refine ⟨((hik i j).add (hik j i)).const_mul _, ((hik i j).sub (hik j i)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_const_mul, integral_add (hik i j) (hik j i),
    integral_sub (hik i j) (hik j i), hmk, hmk]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, sub_self, mul_zero, and_true]
    rw [← div_eq_inv_mul, div_eq_iff (by positivity)]
    calc
      _ = (Real.sqrt 6) ^ 2 / 7 * (α i - m) * 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
      _ = _ := by ring
  · simp [hij, Ne.symm hij]

end HarmonicMap
