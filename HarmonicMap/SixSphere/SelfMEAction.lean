module

public import HarmonicMap.SixSphere.SelfLAEC
import HarmonicMap.SixSphere.SelfOCFiveOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Individual matrix actions in the projection estimate

III.6B.4 of `main.tex`, (6B.6). The symmetric tangential mass and
the skew dual estimate give the two normalized matrix bounds in (EV1).
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The three normalized actions are contractions in the coefficient norm. -/
theorem self_me_action (a : 𝔽) (h : ℝ) (S N : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (hn : Nᵀ = -N) :
    ‖h • a‖ ^ 2 ≤ h ^ 2 * ‖a‖ ^ 2 ∧
      ‖Real.sqrt (6 / 5) • toEuclideanLin S a‖ ^ 2 ≤ ‖S‖ ^ 2 * ‖a‖ ^ 2 ∧
      ‖Real.sqrt 2 • toEuclideanLin N a‖ ^ 2 ≤ ‖N‖ ^ 2 * ‖a‖ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  · rw [Real.sq_sqrt (by norm_num)]
    have hS : 0 ≤ ∑ k, ‖selfLATangent S a k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [(self_la_ec S N hs ht hn a).2.1] at hS
    linarith only [hS]
  · rw [Real.sq_sqrt (by norm_num)]
    by_cases hN : toEuclideanLin N a = 0
    · rw [hN, norm_zero, zero_pow (by decide), mul_zero]
      positivity
    have he := self_oc_five_skew (toEuclideanLin N a) a N hn
    rw [real_inner_self_eq_norm_sq] at he
    apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hN) 2)
    linarith only [he, mul_nonneg (sq_nonneg ⟪toEuclideanLin N a, a⟫) (sq_nonneg ‖N‖)]

end HarmonicMap
