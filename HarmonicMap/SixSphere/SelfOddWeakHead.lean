module

public import HarmonicMap.Defs.SelfRE
public import HarmonicMap.SixSphere.SelfOddPair
import HarmonicMap.SixSphere.SelfSNProject
import HarmonicMap.Analysis.QuadraticLadder
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The weak target at degrees three and five

III.3B.4, `main.tex` lines 12372–12422. Only the diagonal multiplier
survives on the weak target. Apply (SN1) to this single row, then
charge the projection against the degree-five reserve of (RE7).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_weak_projection (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (w : Fin 7 → ℝ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) :
    ‖(sphericalHarmonic 6 5).starProjection
      (quadraticOp (fun i => sphereMul 6 (e i)) w φ)‖ ^ 2 ≤
        20 / (13 * 15) * (∑ i, w i ^ 2) * ‖φ‖ ^ 2 := by
  let X := fun p q : Fin 7 => if q = p then w p • φ else 0
  have hX (p q) : X p q ∈ sphericalHarmonic 6 3 := by
    unfold X
    split
    · exact Submodule.smul_mem _ _ hφ
    · exact Submodule.zero_mem _
  have h₁ (p) : (∑ q, sphereMul 6 (e p) (sphereMul 6 (e q) (X p q))) =
      w p • sphereMul 6 (e p) (sphereMul 6 (e p) φ) := by
    rw [sum_eq_single p]
    · simp only [X, ite_true, map_smul]
    · intro q _ hq
      simp only [X, ite_eq_right hq, map_zero]
    · simp
  have h₂ (p) : (∑ q, ‖X p q‖ ^ 2) = w p ^ 2 * ‖φ‖ ^ 2 := by
    rw [sum_eq_single p]
    · simp only [X, ite_true, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    · intro q _ hq
      simp [X, hq]
    · simp
  have hp := self_sn_project e X hX
  simp only [h₁, h₂, ← sum_mul] at hp
  rw [quadraticOp_apply]
  refine hp.trans_eq ?_
  push_cast
  ring

private theorem odd_weak_coefficient {δ : Fin 6 → ℝ} (hd : ∑ i, δ i = 0)
    {v : ℝ} (hv : ∑ i, δ i ^ 2 = 7 * v) (hv' : v < 0.059) :
    20 / (13 * 15) * (∑ i, selfREWeight δ i ^ 2) ≤ 0.554 * (68.72 - 0.671 * 34) := by
  have h (i : Fin 6) : selfREWeight δ i.castSucc ^ 2 =
      (11.5 / 7) ^ 2 + 2 * (11.5 / 7) * 18 * δ i + 18 ^ 2 * δ i ^ 2 := by
    simp only [selfREWeight, Fin.lastCases_castSucc]
    ring
  rw [Fin.sum_univ_castSucc]
  simp only [h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, hd, hv]
  simp only [selfREWeight, Fin.lastCases_last]
  push_cast
  linarith only [hv']

/-- Cost of the first adjacent pair in the weak-target estimate (RE7). -/
theorem self_odd_weak_head (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {δ : Fin 6 → ℝ} (hd : ∑ i, δ i = 0) {v : ℝ} (hv : ∑ i, δ i ^ 2 = 7 * v)
    (hv' : v < 0.059) {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3)
    (hψ : ψ ∈ sphericalHarmonic 6 5) :
    let Q := quadraticOp (fun i => sphereMul 6 (e i)) (selfREWeight δ)
    2 * ⟪Q φ, ψ⟫ ≤ 0.554 * ‖φ‖ ^ 2 + (68.72 - 0.671 * 34) * ‖ψ‖ ^ 2 := by
  intro Q
  have hp := (odd_weak_projection e (selfREWeight δ) hφ).trans
    (mul_le_mul_of_nonneg_right (odd_weak_coefficient hd hv hv') (sq_nonneg _))
  have he := Submodule.starProjection_inner_eq_zero (Q φ) ψ hψ
  rw [inner_sub_left, sub_eq_zero] at he
  refine self_odd_young (mul_nonneg (by norm_num) (sq_nonneg _))
    (mul_nonneg (by norm_num) (sq_nonneg _)) ?_
  rw [he]
  calc
    _ ≤ ‖(sphericalHarmonic 6 5).starProjection (Q φ)‖ ^ 2 * ‖ψ‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ ≤ _ := (mul_le_mul_of_nonneg_right hp (sq_nonneg ‖ψ‖)).trans_eq (by ring)

end HarmonicMap
