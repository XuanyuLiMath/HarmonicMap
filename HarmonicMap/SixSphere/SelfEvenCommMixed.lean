module

public import HarmonicMap.SixSphere.SelfEvenCommEdges
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed term of the strong commutator

III.3C.4, `main.tex` lines 12770–12792. Trace-freeness bounds the
squared differences of diagonal entries by six times the diagonal
mass. Symmetry halves the available off-diagonal mass.
-/

open Finset

public section

namespace HarmonicMap

private theorem even_comm_diff (f : Fin 6 → ℝ) (hf : ∑ i, f i = 0) (i : Fin 6) :
    (∑ j, (f i - f j) ^ 2) ≤ 6 * ∑ j, f j ^ 2 := by
  have h : (∑ j, f j ^ 2) = 7 * ((∑ j, f j ^ 2) / 7) := by ring
  have hi := (self_g_eight_moments hf h).2.2 i
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hf, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_zero, sub_zero]
  linarith only [hi]

/-- The diagonal and off-diagonal contributions to the mixed commutator. -/
theorem self_even_comm_mixed (δ : Fin 6 → ℝ) {v : ℝ} (hv : 0 ≤ v)
    (hw : ∀ i j, (δ i - δ j) ^ 2 ≤ 14 * v) (F : Fin 7 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, F r i j = F r j i) (hf : ∀ r, ∑ i, F r i i = 0) :
    |2 * ∑ i : Fin 6, ∑ j : Fin 6, (δ i - δ j) ^ 2 *
      ((F i.castSucc i i - F i.castSucc j j) * F j.castSucc j i)| ≤
      Real.sqrt 2352 * v * Real.sqrt (selfEvenDiagSq F) * Real.sqrt (selfEvenOffSq F) := by
  let X := fun i j : Fin 6 => F i.castSucc i i - F i.castSucc j j
  let Y := fun i j : Fin 6 => (δ i - δ j) ^ 2 * F j.castSucc j i
  have hd : 0 ≤ selfEvenDiagSq F := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ho : 0 ≤ selfEvenOffSq F :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hx : (∑ i, ∑ j, X i j ^ 2) ≤ 6 * selfEvenDiagSq F := by
    rw [selfEvenDiagSq, Fin.sum_univ_castSucc (n := 6), mul_add, mul_sum]
    refine le_trans (sum_le_sum fun i _ =>
      even_comm_diff (fun j => F i.castSucc j j) (hf i.castSucc) i) ?_
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))
  have hy : (∑ i, ∑ j, Y i j ^ 2) ≤ (14 * v) ^ 2 * (selfEvenOffSq F / 2) := by
    rw [sum_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (∑ j : Fin 6, ∑ i ∈ univ.erase j, F j.castSucc j i ^ 2) ≤ selfEvenOffSq F / 2 by
        linarith only [self_even_comm_edges F hs]) (sq_nonneg _))
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_erase_add univ (fun i => Y i j ^ 2) (mem_univ j),
      show Y j j = 0 by simp [Y], zero_pow (by decide), add_zero, mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold Y
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (hw i j) 2) (sq_nonneg _)
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun p : Fin 6 × Fin 6 => X p.1 p.2)
    (fun p => Y p.1 p.2)
  simp only [Fintype.sum_prod_type] at hc
  have hm := hc.trans (mul_le_mul hx hy
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have he (i j : Fin 6) : X i j * Y i j = (δ i - δ j) ^ 2 *
      ((F i.castSucc i i - F i.castSucc j j) * F j.castSucc j i) := by
    unfold X Y
    ring
  simp only [he] at hm
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hd, Real.sq_sqrt ho,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2352)]
  linarith only [hm]

end HarmonicMap
