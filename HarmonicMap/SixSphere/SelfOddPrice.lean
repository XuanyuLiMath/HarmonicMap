module

public import HarmonicMap.SixSphere.SelfOddRates
public import HarmonicMap.SixSphere.SelfOddSkewSum
public import HarmonicMap.SixSphere.SelfOddPair
import Mathlib.Tactic.Positivity

/-!
# The skew tail for (RE4)

III.3B.1–2, `main.tex` lines 12192–12227. The estimate (SN1)
suffices on all later pairs. Its limiting coefficient is larger
than the pointwise estimate but is covered by the quadratic
growth of the eigenvalues.
-/

open Finset

public section

namespace HarmonicMap

private theorem odd_price_step {a b m u v G h c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (hu : 0 ≤ u) (hv : 0 ≤ v) (hG : G * (h ^ 2 * (2 / 3)) ≤ a * b)
    (hc : c ^ 2 ≤ G * (h ^ 2 * (2 * m ^ 2 / 3)) * u * v) :
    2 * c ≤ a * m * u + b * m * v := by
  refine self_odd_young (by positivity) (by positivity) (hc.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hG
    (mul_nonneg (sq_nonneg m) (mul_nonneg hu hv))]

/-- The cost of all the skew terms from the pair (5,7) onwards. -/
theorem self_odd_price_sum {m : ℝ} (hm : 0 ≤ m) (N C : ℕ → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hc : ∀ i : ℕ,
      let j := 2 * i + 5
      let k := (j : ℝ) + 2
      let G := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
      let h := 16 * (2 * (j : ℝ) + 7) / 9
      C i ^ 2 ≤ G * (h ^ 2 * (2 * m ^ 2 / 3)) * N i * N (i + 1))
    (n : ℕ) :
    2 * (∑ i ∈ range (n + 1), C i) ≤
      32.1 * m * N 0 + m * (∑ i ∈ range (n + 1),
        (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * N (i + 1)) := by
  let E := fun i => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
  let B := fun i : ℕ => if i = 0 then 69 else 4.08 * (2 * (↑(2 * i + 7) : ℝ) + 7)
  have hB (i) : 0 ≤ B i := by unfold B; split <;> positivity
  have hE : 78 + B 0 ≤ E 0 := by norm_num [B, E, sphericalEigenvalue]
  have he (i : ℕ) : B i + B (i + 1) ≤ E (i + 1) := by
    have h := self_odd_price (2 * (i + 1) + 7) (by omega)
    apply le_trans _ h
    unfold B
    rw [ite_eq_right (Nat.succ_ne_zero i)]
    split
    · subst i
      norm_num
    · push_cast
      linarith
  refine self_odd_skew_sum hm E B N C hN hB hE he (fun i => ?_) ?_ n
  · have h := self_odd_rates (2 * (i + 1) + 5)
    refine odd_price_step (hB i) (hB i) hm (hN _) (hN _) ?_ (hc (i + 1))
    rw [← sq]
    by_cases hi : i = 0
    · subst i
      exact h.2.1 rfl
    · simp only [B, ite_eq_right hi, show 2 * (i + 1) + 5 = 2 * i + 7 by omega] at h ⊢
      exact h.1
  · exact odd_price_step (by norm_num) (by norm_num) hm (hN 0) (hN 1)
      ((self_odd_rates 5).2.2.1 rfl) (hc 0)

end HarmonicMap
