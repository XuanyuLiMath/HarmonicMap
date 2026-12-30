module

public import HarmonicMap.Defs.SelfEvenComm
public import HarmonicMap.SixSphere.SelfEvenCoreRows
import HarmonicMap.Defs.SelfRE

/-!
# Restricting the commutator to the strong source axes

III.3C.4, `main.tex` lines 12764–12812. A scalar shift of either
symmetric matrix does not change the contraction. In particular
both zonal amplitudes cancel.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_comm_shift (A B : Fin 6 → Fin 6 → ℝ)
    (ha : ∀ i j, A i j = A j i) (hb : ∀ i j, B i j = B j i)
    (a b : ℝ) (i j : Fin 6) :
    let R := fun i j => A i j + if i = j then a else 0
    let S := fun i j => B i j + if i = j then b else 0
    (∑ k, (R i k * S j k - R j k * S i k)) =
      ∑ k, (A i k * B j k - A j k * B i k) := by
  intro R S
  have he (k) : R i k * S j k - R j k * S i k =
      A i k * B j k - A j k * B i k +
        ((if i = k then a * B j k - b * A j k else 0) -
         (if j = k then a * B i k - b * A i k else 0)) := by
    unfold R S
    by_cases h : i = k <;> by_cases g : j = k <;>
      simp only [h, g, ite_true, ite_false] <;> ring
  simp only [he, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [ha j i, hb j i, sub_self, add_zero]

/-- After discarding the last coordinate, the contraction only sees the strong matrix. -/
theorem self_even_comm_core (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛)
    (hz : ∀ r, ∀ i j : Fin 7, ¬ (i = Fin.last 6 ↔ j = Fin.last 6) → selfEvenEntry e (V r) i j = 0)
    (i j : Fin 6) :
    let T := fun r : Fin 6 => selfEvenEntry e (V r.castSucc)
    let F := selfEvenCore e V
    (∑ k, (T i i.castSucc k * T j j.castSucc k - T i j.castSucc k * T j i.castSucc k)) =
      ∑ k, (F i.castSucc i k * F j.castSucc j k - F i.castSucc j k * F j.castSucc i k) := by
  intro T F
  let A := fun r (l k : Fin 6) => T r l.castSucc k.castSucc
  have hs (r l k) : A r l k = A r k l := self_even_entry_symm e _ _ _
  have ht (r l : Fin 6) : T r l.castSucc (Fin.last 6) = 0 :=
    hz _ _ _ fun h => Fin.castSucc_ne_last l (h.mpr rfl)
  rw [Fin.sum_univ_castSucc (n := 6)]
  simp only [ht, zero_mul, sub_self, add_zero]
  exact (even_comm_shift (A i) (A j) (hs i) (hs j)
    (selfEvenAxis e V i.castSucc) (selfEvenAxis e V j.castSucc) i j).symm

/-- The diagonal terms of the trace row have zero skew weight. -/
theorem self_even_trace_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (δ : Fin 6 → ℝ) (r : Fin 6) :
    (∑ j, selfREArray δ j r.castSucc * selfEvenEntry e (V j) r.castSucc j) =
      selfEvenTraceRow δ (selfEvenCore e V) r := by
  rw [Fin.sum_univ_castSucc (n := 6)]
  simp only [selfREArray, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero,
    selfEvenTraceRow]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : r = j
  · rw [h, sub_self, zero_mul, zero_mul]
  simp only [selfEvenCore, h, ite_false, add_zero]

end HarmonicMap
