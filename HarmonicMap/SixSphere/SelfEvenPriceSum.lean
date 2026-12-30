module

public import HarmonicMap.SixSphere.SelfEvenRates
public import HarmonicMap.SixSphere.SelfOddRates
public import HarmonicMap.SixSphere.SelfOddSkewSum
public import HarmonicMap.SixSphere.SelfOddPair
import Mathlib.Tactic.Positivity

/-!
# Skew terms on the even tail

III.3C.1, `main.tex` lines 12429–12469. The initial degree-eight
charge uses (SN1) directly. At each higher degree the two charges
are covered by the remaining diagonal.
-/

open Finset

public section

namespace HarmonicMap

/-- The coefficient available for the pairing from degree six, with
the scalar interactions from degree eight already accounted for. -/
theorem self_even_price_sum {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (N C : ℕ → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hc : ∀ i : ℕ,
      let j := 2 * i + 8
      let k := (j : ℝ) + 2
      let G := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
      let h := 16 * (2 * (j : ℝ) + 7) / 9
      C i ^ 2 ≤ G * (h ^ 2 * (2 * m ^ 2 / 3)) * N i * N (i + 1))
    (n : ℕ) :
    (67 + 27 * m) * N 0 + 2 * (∑ i ∈ range n, C i) ≤
      ∑ i ∈ range (n + 1), ((1.406 + m) * sphericalEigenvalue 6 (2 * i + 8) - 78.56) *
        N i := by
  let E := fun i => (1.406 + m) * sphericalEigenvalue 6 (2 * i + 8) - 78.56
  let B := fun i : ℕ => if i = 0 then 77 else 4.08 * (2 * (↑(2 * i + 8) : ℝ) + 7)
  have hB (i) : 0 ≤ B i := by unfold B; split <;> positivity
  have hE : 67 + 27 * m + B 0 * m ≤ E 0 := by
    norm_num [B, E, sphericalEigenvalue]
    linarith
  have he (i : ℕ) : (B i + B (i + 1)) * m ≤ E (i + 1) := by
    refine le_trans ?_ (self_even_price (2 * (i + 1) + 8) (by omega) hm hm')
    refine mul_le_mul_of_nonneg_right ?_ hm
    unfold B
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    split
    · subst i
      norm_num
    · push_cast
      linarith
  refine self_odd_sum (fun i => E i * N i) C (fun i => B i * m * N i) _ ?_
    (fun i => mul_nonneg (mul_nonneg (hB i) hm) (hN i)) (fun i => ?_) n
  · rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hE (hN 0)
  · have hcap :
        let k := (↑(2 * i + 8) : ℝ) + 2
        let G := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
        let h := 16 * (2 * (↑(2 * i + 8) : ℝ) + 7) / 9
        G * (h ^ 2 * (2 / 3)) ≤ B i ^ 2 := by
      by_cases hi : i = 0
      · subst i
        exact (self_even_rates 8).2 rfl
      · simp only [B, ite_eq_right hi]
        exact (self_odd_rates _).1
    have hpair : 2 * C i ≤ B i * m * N i + B i * m * N (i + 1) := by
      refine self_odd_young (mul_nonneg (mul_nonneg (hB _) hm) (hN _))
        (mul_nonneg (mul_nonneg (hB _) hm) (hN _)) ((hc i).trans ?_)
      linarith only [mul_le_mul_of_nonneg_right hcap
        (mul_nonneg (sq_nonneg m) (mul_nonneg (hN i) (hN (i + 1))))]
    linarith only [hpair, mul_le_mul_of_nonneg_right (he i) (hN (i + 1))]

end HarmonicMap
