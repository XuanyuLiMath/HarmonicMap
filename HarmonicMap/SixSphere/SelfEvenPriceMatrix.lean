module

public import HarmonicMap.SixSphere.SelfEvenPriceDiagonal
public import HarmonicMap.SixSphere.SelfEvenPrice

/-!
# Scalar part of (RE10) on the reflection-even quadratic

III.3C.4, `main.tex` lines 12622–12714. The diagonal cost includes
the trace. Each remaining entry lies on a strong pair and receives
the off-diagonal price.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_price_triangle (B : Fin 7 → Fin 7 → ℝ)
    (hr : ∀ i : Fin 6, B (Fin.last 6) i.castSucc = 0)
    (hc : ∀ i : Fin 6, B i.castSucc (Fin.last 6) = 0) :
    (∑ i, ∑ j, B i j) = (∑ i, B i i) +
      ∑ i : Fin 6, ∑ j ∈ univ.erase i, B i.castSucc j.castSucc := by
  have he (i : Fin 6) : (∑ j, B i.castSucc j) =
      B i.castSucc i.castSucc + ∑ j ∈ univ.erase i, B i.castSucc j.castSucc := by
    rw [Fin.sum_univ_castSucc, hc, add_zero]
    exact (add_sum_erase univ (fun j : Fin 6 => B i.castSucc j.castSucc) (mem_univ i)).symm
  have hl : (∑ j, B (Fin.last 6) j) = B (Fin.last 6) (Fin.last 6) := by
    rw [Fin.sum_univ_castSucc]
    simp only [hr, sum_const_zero, zero_add]
  rw [Fin.sum_univ_castSucc, hl, Fin.sum_univ_castSucc (n := 6)]
  simp only [he, sum_add_distrib]
  abel

/-- Entry estimate with the mixed positions excluded, for a single target row. -/
theorem self_even_price_matrix {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7)
    (hl₀ : 0 ≤ x (Fin.last 6)) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (T : Fin 7 → Fin 7 → ℝ) (hr : ∀ i : Fin 6, T (Fin.last 6) i.castSucc = 0)
    (hc : ∀ i : Fin 6, T i.castSucc (Fin.last 6) = 0)
    {a : ℝ} {f : Fin 6 → ℝ} (h₇ : T (Fin.last 6) (Fin.last 6) = 6 * a)
    (hf' : ∀ i : Fin 6, T i.castSucc i.castSucc = f i - a) (hf : ∑ i, f i = 0) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let m := Real.sqrt v
    let K := 27.636 + 20.5 * m
    let S := ∑ i, W i ^ 2
    let o := ∑ i : Fin 6, ∑ j ∈ univ.erase i, T i.castSucc j.castSucc ^ 2
    (4.8 + 15 * ℓ + (176 / 9) ^ 2 * 0.312 * m ^ 2 / K) * (42 * a ^ 2) +
      (23.4 * (1 - m / 0.243) + 13.08 * (m / 0.243)) * (∑ i, f i ^ 2) -
      2 * (1.35 * (m / 0.243)) * (Real.sqrt 42 * |a|) * Real.sqrt (∑ i, f i ^ 2) +
      (23.4 * (1 - m / 0.243) + 17.10 * (m / 0.243)) * o ≤
        selfEvenScalar x (selfREWeight δ) W K S T := by
  intro ℓ v δ J W m K S o
  let R := selfEvenPrice x (selfREWeight δ) W K S
  let B := fun i j => R i j * T i j ^ 2
  let w := (4 : ℝ) / 143 - 2 / 63 + 16 / 847
  have hd := self_even_price_diagonal hs hl₀ hl hv hv' (fun i => T i i) h₇ hf' hf
  have ho : (23.4 * (1 - m / 0.243) + 17.10 * (m / 0.243)) * o ≤
      ∑ i : Fin 6, ∑ j ∈ univ.erase i, B i.castSucc j.castSucc := by
    unfold o
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    exact mul_le_mul_of_nonneg_right
      (self_even_price_off hs hl₀ hl hv hv' (mem_erase.mp hj).1.symm) (sq_nonneg _)
  have hB := even_price_triangle B (fun i => by unfold B; rw [hr]; ring)
    (fun i => by unfold B; rw [hc]; ring)
  change _ ≤ (∑ i, ∑ j, B i j) - w * (∑ i, W i * T i i) ^ 2 / K
  rw [hB, add_sub_right_comm (∑ i, B i i)]
  exact add_le_add hd ho

end HarmonicMap
