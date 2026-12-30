module

public import HarmonicMap.SixSphere.SelfAKFirst
public import HarmonicMap.SixSphere.SelfAKPair
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# The lowering matrix in the even comparison

III.5A.3 of `main.tex`. The shift contains the fixed mean and the current symmetric
coefficient. The mean commutes with the diagonal multiplier.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Squared norm of a real combination of two matrices. -/
theorem self_ak_difference (T S : 𝕄) (a : ℝ) :
    ‖T - a • S‖ ^ 2 = ‖T‖ ^ 2 - 2 * a * (T * Sᵀ).trace + a ^ 2 * ‖S‖ ^ 2 := by
  have h : (S * Tᵀ).trace = (T * Sᵀ).trace := by
    rw [← trace_transpose (S * Tᵀ), transpose_mul, transpose_transpose]
  rw [← self_ak_trace]
  simp only [transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, trace_sub, trace_smul, self_ak_trace, h, smul_eq_mul]
  ring

/-- The four factors involving the lowering direction in the cost of (5A.3). -/
theorem self_ak_expand (T S N : 𝕄) (ht : Tᵀ = T) (hn : Nᵀ = -N) (t : ℝ) :
    let M := (Real.sqrt 24 / 4) • T
    let W := T - (t / 2) • S
    let m := fun A D : 𝕄 => (A * M * Dᵀ).trace
    m S W = m S T - t / 2 * m S S ∧ m N W = -(t / 2) * m N S ∧
      (T * Wᵀ).trace = ‖T‖ ^ 2 - t / 2 * (T * Sᵀ).trace ∧
      ‖W‖ ^ 2 = ‖T‖ ^ 2 - t * (T * Sᵀ).trace + t ^ 2 / 4 * ‖S‖ ^ 2 := by
  intro M W m
  have h : (M * Tᵀ)ᵀ = M * Tᵀ := by
    unfold M
    rw [transpose_mul, transpose_transpose, transpose_smul, ht, Matrix.mul_smul,
      Matrix.smul_mul]
  have he (A : 𝕄) : (A * Wᵀ).trace = (A * Tᵀ).trace - t / 2 * (A * Sᵀ).trace := by
    unfold W
    rw [transpose_sub, transpose_smul, Matrix.mul_sub, Matrix.mul_smul A,
      trace_sub, trace_smul, smul_eq_mul]
  refine ⟨he _, ?_, (he T).trans ?_, (self_ak_difference T S (t / 2)).trans ?_⟩
  · unfold m
    rw [he, Matrix.mul_assoc N M Tᵀ, self_ak_skew_trace _ _ h hn]
    ring
  · rw [self_ak_trace]
  · ring

end HarmonicMap
