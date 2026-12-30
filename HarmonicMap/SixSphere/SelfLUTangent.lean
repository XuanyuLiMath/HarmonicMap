module

public import HarmonicMap.SixSphere.SelfLAEC
import HarmonicMap.SixSphere.SelfOCFiveOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Joint bound for the tangential sources

III.6B.3 of `main.tex`. Keep the mixed product in (EV8) and complete
the square on the two matrix images before bounding the skew part.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lu_skew (N : 𝕄) (hn : Nᵀ = -N) (a : 𝔽) :
    ‖toEuclideanLin N a‖ ^ 2 ≤ ‖N‖ ^ 2 * ‖a‖ ^ 2 / 2 := by
  by_cases h : toEuclideanLin N a = 0
  · rw [h, norm_zero, zero_pow (by decide)]
    positivity
  have he := self_oc_five_skew (toEuclideanLin N a) a N hn
  rw [real_inner_self_eq_norm_sq] at he
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr h) 2)
  linarith only [he, mul_nonneg (sq_nonneg ⟪toEuclideanLin N a, a⟫) (sq_nonneg ‖N‖)]

/-- The two tangential inputs have weights 1/24 and 1/4 for every direction. -/
theorem self_lu_tangent (S N : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) (hn : Nᵀ = -N) (a : 𝔽) :
    (∑ i, ‖selfLATangent S a i + selfLATangent N a i‖ ^ 2) ≤
      (‖S‖ ^ 2 / 24 + ‖N‖ ^ 2 / 4) * ‖a‖ ^ 2 := by
  obtain ⟨-, hS, hN⟩ := self_la_ec S N hs ht hn a
  have he := self_la_ev_skew S N hs ht hn a a
  have h := sq_nonneg ‖toEuclideanLin S a - (2 : ℝ) • toEuclideanLin N a‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  simp only [norm_add_sq_real, Finset.sum_add_distrib, ← Finset.mul_sum, hS, hN, he]
  linarith only [h, lu_skew N hn a]

end HarmonicMap
