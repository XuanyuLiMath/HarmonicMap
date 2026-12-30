module

public import HarmonicMap.SixSphere.SelfAKPair
import HarmonicMap.SixSphere.SelfMultiplierFourth
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.NormNum

/-!
# The fourth moment of the symmetric strong mode

III.5A.1 of `main.tex`. Express the two Frobenius norms by traces
and apply the centered six-coordinate estimate from III.2C.2.
-/

open Finset Matrix Unitary
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_trace_square (S : 𝕄) (hs : Sᵀ = S) :
    ‖S‖ ^ 2 = (S ^ 2).trace := by
  rw [← self_ak_trace, hs, sq]

/-- Fourth moment bound for a symmetric trace-free matrix of size six. -/
theorem self_ak_fourth (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) :
    ‖S * S‖ ^ 2 ≤ 0.70 * ‖S‖ ^ 4 := by
  have hS : S.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  have h₀ : ∑ i, hS.eigenvalues i = 0 := hS.trace_eq_sum_eigenvalues.symm.trans ht
  have htrace (k : ℕ) : (S ^ k).trace = ∑ i, hS.eigenvalues i ^ k := by
    conv_lhs =>
      rw [hS.spectral_theorem, ← map_pow, conjStarAlgAut_apply, trace_mul_cycle,
        coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
    simp
  have hs₂ : (S ^ 2)ᵀ = S ^ 2 := by rw [transpose_pow, hs]
  rw [← sq S, ak_trace_square _ hs₂, ← pow_mul, show ‖S‖ ^ 4 = (‖S‖ ^ 2) ^ 2 by rw [← pow_mul],
    ak_trace_square _ hs, htrace, htrace, show (0.70 : ℝ) = 0.7 by norm_num]
  exact self_multiplier_fourth _ h₀

end HarmonicMap
