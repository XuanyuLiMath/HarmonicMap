module

public import HarmonicMap.Defs.SelfRE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# The coefficients of the rotation identity

III.3A.2, `main.tex` lines 11922–11955. The last axis contributes to
the scalar weight and has zero row and column in the skew array.
-/

open Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1

/-- In (RE1), the diagonal weight has zero trace, the rotation array is
skew, and the scalar multiplier is the diagonal quadratic on the sphere. -/
theorem self_re_weight (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {δ : Fin 6 → ℝ}
    (hδ : ∑ i, δ i = 0) :
    (∑ i, selfREWeight δ i) = 0 ∧
    (∀ i r, selfREArray δ i r = -selfREArray δ r i) ∧
    (∀ ξ : 𝕊, 11.5 * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * (∑ i : Fin 6, δ i * ⟪(ξ : 𝔼), e i.castSucc⟫ ^ 2) =
      ∑ i, selfREWeight δ i * ⟪(ξ : 𝔼), e i⟫ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.sum_univ_castSucc]
    simp only [selfREWeight, Fin.lastCases_castSucc, Fin.lastCases_last,
      sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, hδ]
    norm_num
  · intro i r
    induction i using Fin.lastCases <;> induction r using Fin.lastCases <;>
      simp only [selfREArray, Fin.lastCases_last, Fin.lastCases_castSucc, neg_zero, neg_sub]
  · intro ξ
    have h := e.sum_sq_inner_left (ξ : 𝔼)
    rw [Fin.sum_univ_castSucc, mem_sphere_zero_iff_norm.mp ξ.property, one_pow] at h
    rw [Fin.sum_univ_castSucc (n := 6)]
    simp only [selfREWeight, Fin.lastCases_castSucc, Fin.lastCases_last,
      sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
    linarith only [h]

end HarmonicMap
