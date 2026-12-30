module

public import HarmonicMap.Defs.SelfWHSharp
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Summing the seven component estimates

III.4A.4, `main.tex` lines 13849–13933. The weak sector is a
single component. The shift vanishes on all six strong components.
-/

open Finset

public section

namespace HarmonicMap

/-- Collect the first six coordinates and the final coordinate separately. -/
theorem self_wh_sum_with_charge (sharp : Bool) (U V W : Fin 7 → ℕ → ℝ) (X m b : Fin 7 → ℝ)
    (A B T : ℕ → ℝ) (c : ℝ)
    (hA : ∀ j, ∑ i, U i j = A j) (hB : ∀ j, ∑ i, V i j = B j)
    (hT : ∀ j, ∑ i, W i j = T j) (hm : HasSum A 1)
    (h : ∀ i : Fin 7,
      let d : ℝ := if i = Fin.last 6 then 26.25 else 0
      let k := if i = Fin.last 6 then selfWHCharge sharp (m i) (b i) else 17 * (m i + b i / 5) ^ 2
      Summable (U i) ∧ Summable (W i) ∧
      c * (20 * V i 1 - 2.5 * ∑' j, W i j) + d * X i ≤
        7.5 * ((∑' j, U i j) - U i 1) + k -
          55 * c * V i 4) :
    c * (20 * B 1 - 2.5 * ∑' j, T j) + 26.25 * X (Fin.last 6) ≤
      7.5 * (1 - A 1) + 17 * (∑ i : Fin 6, (m i.castSucc + b i.castSucc / 5) ^ 2) +
        selfWHCharge sharp (m (Fin.last 6)) (b (Fin.last 6)) - 55 * c * B 4 := by
  have hu : (∑ i, ∑' j, U i j) = 1 := by
    have ht := hasSum_sum (s := univ) fun i _ => (h i).1.hasSum
    simp only [hA] at ht
    exact ht.unique hm
  have hw : (∑ i, ∑' j, W i j) = ∑' j, T j := by
    have ht := hasSum_sum (s := univ) fun i _ => (h i).2.1.hasSum
    simp only [hT] at ht
    exact ht.tsum_eq.symm
  have hx : (∑ i : Fin 7, (if i = Fin.last 6 then (26.25 : ℝ) else 0) * X i) =
      26.25 * X (Fin.last 6) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ite_false, ite_true, zero_mul, sum_const_zero, zero_add]
  have hk : (∑ i : Fin 7, if i = Fin.last 6 then selfWHCharge sharp (m i) (b i)
      else 17 * (m i + b i / 5) ^ 2) = 17 * (∑ i : Fin 6, (m i.castSucc + b i.castSucc / 5) ^ 2) +
        selfWHCharge sharp (m (Fin.last 6)) (b (Fin.last 6)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ite_false, ite_true, ← mul_sum]
  have hs := sum_le_sum (s := univ) fun i _ => (h i).2.2
  rw [sum_add_distrib, hx, ← mul_sum, sum_sub_distrib, ← mul_sum, hB, ← mul_sum, hw,
    sum_sub_distrib, sum_add_distrib, hk, ← mul_sum, sum_sub_distrib, hu, hA, ← mul_sum,
    hB] at hs
  linarith only [hs]

/-- Collect the first six coordinates and the final coordinate separately. -/
theorem self_wh_sum (U V W : Fin 7 → ℕ → ℝ) (X m b : Fin 7 → ℝ)
    (A B T : ℕ → ℝ) (c : ℝ)
    (hA : ∀ j, ∑ i, U i j = A j) (hB : ∀ j, ∑ i, V i j = B j)
    (hT : ∀ j, ∑ i, W i j = T j) (hm : HasSum A 1)
    (h : ∀ i : Fin 7,
      let d : ℝ := if i = Fin.last 6 then 26.25 else 0
      let k : ℝ := if i = Fin.last 6 then 29 else 17
      Summable (U i) ∧ Summable (W i) ∧
      c * (20 * V i 1 - 2.5 * ∑' j, W i j) + d * X i ≤
        7.5 * ((∑' j, U i j) - U i 1) + k * (m i + b i / 5) ^ 2 -
          55 * c * V i 4) :
    c * (20 * B 1 - 2.5 * ∑' j, T j) + 26.25 * X (Fin.last 6) ≤
      7.5 * (1 - A 1) + 17 * (∑ i : Fin 6, (m i.castSucc + b i.castSucc / 5) ^ 2) +
        29 * (m (Fin.last 6) + b (Fin.last 6) / 5) ^ 2 - 55 * c * B 4 := by
  refine self_wh_sum_with_charge false U V W X m b A B T c hA hB hT hm ?_
  intro i
  simpa only [selfWHCharge, Bool.false_eq_true, ite_false, ite_mul] using h i

end HarmonicMap
