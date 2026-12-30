module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith

/-!
# The odd tail in the comparison for (G12)

III.1.20, `main.tex` lines 8978–9016. Separate the degree-three
contribution before applying the odd estimate from degree five on.
Only the sum of the differences between the two tail bounds needs
to be nonnegative.
-/

public section

namespace HarmonicMap

/-- Stated once for its uses here and in `SelfEvenCollect`. -/
theorem self_g_twelve_odd_step {A : ℕ → ℝ} (hA : Summable A) (j : ℕ) :
    (∑' i : ℕ, A (2 * i + j)) = A j + ∑' i : ℕ, A (2 * i + (j + 2)) := by
  have ho : Summable fun i : ℕ => A (2 * i + j) :=
    hA.comp_injective (i := fun i : ℕ => 2 * i + j) (fun _ _ h => by simpa using h)
  rw [← ho.sum_add_tsum_nat_add 1, Finset.sum_range_one, mul_zero, zero_add]
  exact congrArg (A j + ·) (tsum_congr fun i => by
    rw [show 2 * (i + 1) + j = 2 * i + (j + 2) by omega])

/-- With zero linear term the odd series consists of the cubic term
and the tail starting at degree five. -/
theorem self_g_twelve_parity {A : ℕ → ℝ} (hA : Summable A) (h₁ : A 1 = 0) :
    (∑' j, A j) = (∑' i, A (2 * i)) + (A 3 + ∑' i, A (2 * i + 5)) := by
  have he : Summable fun i : ℕ => A (2 * i) :=
    hA.comp_injective (i := fun i : ℕ => 2 * i) (fun _ _ h => by simpa using h)
  have ho : Summable fun i : ℕ => A (2 * i + 1) :=
    hA.comp_injective (i := fun i : ℕ => 2 * i + 1) (fun _ _ h => by simpa using h)
  rw [← tsum_even_add_odd he ho, self_g_twelve_odd_step hA 1, h₁, zero_add,
    self_g_twelve_odd_step hA 3]

/-- Sum the odd estimates and restore the cubic correction in (G12). -/
theorem self_g_twelve_sum {A q R J B : ℕ → ℝ} (hA : Summable A) (hq : Summable q)
    (hr : Summable R) (hJ : Summable J) (hB : Summable B) (hA₁ : A 1 = 0)
    (hm : 0 ≤ ∑' i : ℕ, (B (2 * i + 5) - J (2 * i + 5)))
    (h : ∀ j, 5 ≤ j → A j ≤ 5.4 * q j + 0.4166 * R j + J j) :
    (∑' j, A j) ≤ (∑' i, A (2 * i)) + 5.4 * (∑' i, q (2 * i + 3)) +
      0.4166 * (∑' i, R (2 * i + 5)) + (∑' i, B (2 * i + 5)) - (5.4 * q 3 - A 3) := by
  have tail {f : ℕ → ℝ} (hf : Summable f) : Summable fun i : ℕ => f (2 * i + 5) :=
    hf.comp_injective (i := fun i : ℕ => 2 * i + 5) (fun _ _ h' => by simpa using h')
  have hq' := (tail hq).mul_left 5.4
  have hr' := (tail hr).mul_left 0.4166
  have ht := (tail hA).tsum_le_tsum (fun i => h (2 * i + 5) (by omega))
    ((hq'.add hr').add (tail hJ))
  rw [(hq'.add hr').tsum_add (tail hJ), hq'.tsum_add hr', tsum_mul_left, tsum_mul_left] at ht
  rw [(tail hB).tsum_sub (tail hJ)] at hm
  rw [self_g_twelve_parity hA hA₁, self_g_twelve_odd_step hq 3]
  linarith only [ht, hm]

end HarmonicMap
