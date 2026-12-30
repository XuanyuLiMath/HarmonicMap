module

public import HarmonicMap.SixSphere.SelfEvenCommOff
public import HarmonicMap.SixSphere.SelfEvenCommMixed
public import HarmonicMap.SixSphere.SelfEvenCommSplit
public import HarmonicMap.SixSphere.SelfEvenTraceSpread
import HarmonicMap.SixSphere.SelfEvenFourthSpread

/-!
# Bounds on the matrix terms in the lower projection pairing

III.3C.4, `main.tex` lines 12764–12813. The trace interaction is
separated into a zonal part and a strong diagonal part. The
commutator acts only on the strong input.
-/

open Finset

public section

namespace HarmonicMap

/-- The two types of inputs to the commutator on the strong block. -/
theorem self_even_comm_bound {δ : Fin 6 → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hδ : ∑ i, δ i = 0) (h₂ : ∑ i, δ i ^ 2 = 7 * v)
    (hw : ∀ i j, (δ i - δ j) ^ 2 ≤ 14 * v)
    (F : Fin 7 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, F r i j = F r j i) (hf : ∀ r, ∑ i, F r i i = 0) :
    let D := Real.sqrt (selfEvenDiagSq F)
    let O := Real.sqrt (selfEvenOffSq F)
    |selfEvenComm δ F| ≤ 20.41 * v * O ^ 2 + Real.sqrt 2352 * v * D * O := by
  intro D O
  let G := fun r i j => if i = j then 0 else F r i j
  have hg (r i j) : G r i j = G r j i := by
    unfold G
    simp only [eq_comm (a := j) (b := i), hs r j i]
  have hz (r i) : G r i i = 0 := ite_eq_left rfl
  have he := self_even_comm_off δ hv hw (self_even_fourth_spread hv hδ h₂).2.1 G hg hz
  have ho : O ^ 2 = selfEvenOffSq F :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨h, hG⟩ := self_even_comm_split δ F hs
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add
    (he.trans_eq (congrArg (20.41 * v * ·) (hG.trans ho.symm)))
    (self_even_comm_mixed δ hv hw F hs hf))

/-- Signed contribution of the trace product before inserting its common constant. -/
theorem self_even_trace_bound {δ : Fin 6 → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h₂ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hw : ∀ i, ∑ j, (δ i - δ j) ^ 2 ≤ 42 * m ^ 2)
    (F : Fin 7 → Fin 6 → Fin 6 → ℝ) (hs : ∀ r i j, F r i j = F r j i)
    (a : Fin 7 → ℝ) {d q : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) :
    let P := Real.sqrt (∑ r, 42 * a r ^ 2)
    let D := Real.sqrt (selfEvenDiagSq F)
    let O := Real.sqrt (selfEvenOffSq F)
    let s := fun i => ∑ k, δ k * F i k k
    let U := selfEvenTraceRow δ F
    (∑ i : Fin 6, (7 * d * a i.castSucc - q * s i.castSucc) * U i) ≤
      d * (Real.sqrt (7 / 6) * P * Real.sqrt 21 * m * O) + q * (Real.sqrt 147 * m ^ 2 * D * O) := by
  intro P D O s U
  obtain ⟨ha, hf⟩ := self_even_trace_estimate hm h₂ hw F hs a
  have he (i : Fin 6) : (7 * d * a i.castSucc - q * s i.castSucc) * U i =
      d * (7 * a i.castSucc * U i) - q * (s i.castSucc * U i) := by ring
  rw [sum_congr rfl (fun i _ => he i), sum_sub_distrib, ← mul_sum, ← mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp ha).2 hd
  have h₂' := mul_le_mul_of_nonneg_left (abs_le.mp hf).1 hq
  rw [mul_neg] at h₂'
  rw [← sub_neg_eq_add]
  exact sub_le_sub h₁ h₂'

end HarmonicMap
