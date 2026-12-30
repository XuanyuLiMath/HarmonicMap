module

public import HarmonicMap.Defs.SelfAK
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum

/-!
# Normalization of the quadratic multiplier in (HT)

III.5B.1 of `main.tex`. The degree-one matrix in III.5A.1 includes
the size of the multiplier. Factor out that size as in (AX5).
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- A nonzero spread gives a trace-free multiplier of squared Frobenius norm 24. -/
theorem self_ht_theta (v : 𝕄) (hv : vᵀ = v) (h₀ : v.trace = 0) (hn : v ≠ 0) :
    let T := (Real.sqrt 24 / ‖v‖) • v
    Tᵀ = T ∧ T.trace = 0 ∧ ‖T‖ ^ 2 = 24 ∧
      ∀ w : 𝔽, (54 * ‖v‖) * ⟪w, Matrix.toEuclideanLin T w⟫ =
        selfAKTheta ((54 : ℝ) • v) w := by
  have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  dsimp only
  refine ⟨?_, ?_, ?_, fun w => ?_⟩
  · rw [transpose_smul, hv]
  · rw [trace_smul, h₀, smul_zero]
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_pow, div_mul_cancel₀ _ h,
      Real.sq_sqrt (by norm_num)]
  · simp only [selfAKTheta, map_smul, LinearMap.smul_apply, real_inner_smul_right]
    rw [mul_assoc, ← mul_assoc ‖v‖, mul_div_cancel₀ _ h, mul_left_comm]

/-- At zero spread the multiplier vanishes. -/
theorem self_ht_theta_zero (w : 𝔽) : selfAKTheta ((54 : ℝ) • (0 : 𝕄)) w = 0 := by
  simp [selfAKTheta]

end HarmonicMap
