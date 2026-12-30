module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
import HarmonicMap.SixSphere.SelfMultiplierFourth
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The row bound for a quadratic multiplier

III.2C.2, `main.tex` lines 11314–11331. The squared row lengths
are the diagonal entries of the square of the symmetric matrix.
Including the other entries bounds their squared sum by the fourth
moment of its six eigenvalues.
-/

open Finset Matrix Unitary

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem multiplier_row_sq (W : 𝕄) (hs : Wᵀ = W) (i : Fin 6) :
    (W ^ 2) i i = ∑ j, W i j ^ 2 := by
  rw [sq, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  have hij : W j i = W i j := congrArg (fun A : 𝕄 => A i j) hs
  rw [hij, sq]

private theorem multiplier_trace_pow {W : 𝕄} (hW : W.IsHermitian) (k : ℕ) :
    (W ^ k).trace = ∑ i, hW.eigenvalues i ^ k := by
  conv_lhs =>
    rw [hW.spectral_theorem, ← map_pow, conjStarAlgAut_apply, trace_mul_cycle,
      coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  simp

/-- The trace-free condition gives the sharp degree-two bound for the six row masses. -/
theorem self_multiplier_rows (W : 𝕄) (hs : Wᵀ = W) (ht : W.trace = 0) :
    (∑ i, (∑ j, W i j ^ 2) ^ 2) ≤ 0.7 * (∑ i, ∑ j, W i j ^ 2) ^ 2 := by
  have hW : W.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  have h₀ : ∑ i, hW.eigenvalues i = 0 := hW.trace_eq_sum_eigenvalues.symm.trans ht
  have hs₂ : (W ^ 2)ᵀ = W ^ 2 := by rw [transpose_pow, hs]
  calc
    _ ≤ (W ^ 4).trace := by
      rw [show W ^ 4 = (W ^ 2) ^ 2 by rw [← pow_mul]]
      simp only [Matrix.trace, diag_apply, multiplier_row_sq _ hs₂, ← multiplier_row_sq _ hs]
      refine sum_le_sum fun i _ => ?_
      exact single_le_sum (f := fun j => (W ^ 2) i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    _ ≤ 0.7 * (W ^ 2).trace ^ 2 := by
      rw [multiplier_trace_pow hW, multiplier_trace_pow hW]
      exact self_multiplier_fourth _ h₀
    _ = _ := by simp only [Matrix.trace, diag_apply, multiplier_row_sq _ hs]

end HarmonicMap
