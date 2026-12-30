module

public import HarmonicMap.SixSphere.SelfOddRates
public import HarmonicMap.SixSphere.SelfOddSkewSum
public import HarmonicMap.SixSphere.SelfOddPair
import Mathlib.Tactic.Positivity

/-!
# Skew charges on the strong odd-angular block

III.3B.3, `main.tex` lines 12261–12275. Keep 0.60 times the eigenvalue
from degree seven onward. The asymmetric charge on the first pair
leaves a cost proportional to the spread at degree five.
-/

open Finset

public section

namespace HarmonicMap

private theorem odd_strong_step {a m u v G h c : ℝ}
    (ha : 0 ≤ a) (hm : 0 ≤ m) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hG : G * (h ^ 2 * (2 / 3)) ≤ a ^ 2)
    (hc : c ^ 2 ≤ G * (h ^ 2 * (2 * m ^ 2 / 3)) * u * v) :
    2 * c ≤ a * m * u + a * m * v := by
  refine self_odd_young (by positivity) (by positivity) (hc.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hG
    (mul_nonneg (sq_nonneg m) (mul_nonneg hu hv))]

/-- Pay the skew pairings from degree five, with a fixed charge of 80.5
at degree seven for the first pair. -/
theorem self_odd_strong_price {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (N C : ℕ → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hc : ∀ i : ℕ,
      let j := 2 * i + 5
      let k := (j : ℝ) + 2
      let G := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
      let h := 16 * (2 * (j : ℝ) + 7) / 9
      C i ^ 2 ≤ G * (h ^ 2 * (2 * m ^ 2 / 3)) * N i * N (i + 1))
    (n : ℕ) :
    2 * (∑ i ∈ range (n + 1), C i) ≤
      31.1 * m ^ 2 * N 0 + (∑ i ∈ range (n + 1),
        (1.73 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * N (i + 1)) := by
  let E := fun i => 1.73 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
  let B := fun i : ℕ => if i = 0 then 69 else 4.08 * (2 * (↑(2 * i + 7) : ℝ) + 7)
  have hB (i) : 0 ≤ B i := by unfold B; split <;> positivity
  have he (i : ℕ) : (B i + B (i + 1)) * m ≤ E (i + 1) := by
    refine (mul_le_mul_of_nonneg_left hm' (add_nonneg (hB _) (hB _))).trans ?_
    unfold B E sphericalEigenvalue
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    split
    · subst i
      norm_num
    · push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]
  have h₀ : 2 * C 0 ≤ 31.1 * m ^ 2 * N 0 + 80.5 * N 1 := by
    refine self_odd_young (mul_nonneg (by positivity) (hN 0))
      (mul_nonneg (by norm_num) (hN 1)) ((hc 0).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right ((self_odd_rates 5).2.2.2 rfl)
      (mul_nonneg (sq_nonneg m) (mul_nonneg (hN 0) (hN 1)))]
  have hpair (i : ℕ) : 2 * C (i + 1) ≤ B i * m * N (i + 1) + B i * m * N (i + 2) := by
    have h := self_odd_rates (2 * (i + 1) + 5)
    refine odd_strong_step (hB i) hm (hN _) (hN _) ?_ (hc (i + 1))
    by_cases hi : i = 0
    · subst i
      exact h.2.1 rfl
    · simp only [B, ite_eq_right hi, show 2 * (i + 1) + 5 = 2 * i + 7 by omega] at h ⊢
      exact h.1
  let A := fun i => E i * N (i + 1)
  let R := fun i => B i * m * N (i + 1)
  have hD : 80.5 * N 1 + R 0 ≤ A 0 := by
    have hE : 80.5 + B 0 * m ≤ E 0 := by
      norm_num [B, E, sphericalEigenvalue]
      linarith only [hm']
    unfold A R
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hE (hN 1)
  have hR (i) : 0 ≤ R i := mul_nonneg (mul_nonneg (hB _) hm) (hN _)
  have hC (i) : 2 * C (i + 1) + R (i + 1) ≤ R i + A (i + 1) := by
    unfold R A
    linarith only [hpair i, mul_le_mul_of_nonneg_right (he i) (hN (i + 2))]
  have ht := self_odd_sum A (fun i => C (i + 1)) R _ hD hR hC n
  change 2 * (∑ i ∈ range (n + 1), C i) ≤ 31.1 * m ^ 2 * N 0 + ∑ i ∈ range (n + 1), A i
  rw [sum_range_succ' C]
  linarith only [h₀, ht]

end HarmonicMap
