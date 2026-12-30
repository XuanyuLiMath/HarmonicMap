module

public import HarmonicMap.Defs.SelfWRBand
import HarmonicMap.SixSphere.SelfWROddPivot
import HarmonicMap.SixSphere.SelfWRChain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite odd weak radial forms

III.4A.3, `main.tex` lines 13780–13817. Separate the zero
degree-one coefficient before completing the squares from
degree three. Keep the final diagonal for the limiting step.
-/

open Finset

public section

namespace HarmonicMap

/-- The finite endpoint inequality of (WH0). -/
theorem self_wr_odd_rows (F : ℕ → ℝ) (hf : F 1 = 0) (τ : ℝ) (ht : τ = 0 ∨ τ = 1)
    (n : ℕ) :
    0 ≤ (∑ i ∈ range n, selfWRBand 7.0376 (42.45 + 28 * τ) 0.6763 (126.74 + 18 * τ)
      F (2 * i + 1)) + selfWROddP τ (2 * n + 1) * F (2 * n + 1) ^ 2 := by
  cases n with
  | zero => simp [hf]
  | succ n =>
    let J := fun i : ℕ => 2 * i + 3
    let G := fun i => F (J i)
    let P := fun i => selfWROddP τ (J i)
    let D := fun i => selfWROddD τ (J i)
    let B := fun i => selfWROddB τ (J i)
    have step (i : ℕ) : J (i + 1) = J i + 2 := by unfold J; omega
    have pivot (i) := self_wr_odd_pivot τ ht (J i) (by unfold J; omega)
      (show Odd (J i) from ⟨i + 1, by unfold J; omega⟩)
    have hp (i) : 0 < P (i + 1) := by unfold P; rw [step]; exact (pivot i).2.1
    have hd (i) : P i + B i ^ 2 / P (i + 1) ≤ D i := by
      unfold P
      rw [step]
      exact (pivot i).2.2
    have h := self_wr_chain D B P G hp hd n
    have h₀ : 0 ≤ (∑ i ∈ range n, (D i * G i ^ 2 - 2 * B i * G i * G (i + 1))) +
        P n * G n ^ 2 :=
      (add_nonneg (mul_nonneg (pivot 0).1 (sq_nonneg _))
        (sum_nonneg fun i _ => mul_nonneg (hp i).le (sq_nonneg _))).trans h
    let Y := selfWRBand 7.0376 (42.45 + 28 * τ) 0.6763 (126.74 + 18 * τ) F
    have hY (i) : Y (J i) = D i * G i ^ 2 - 2 * B i * G i * G (i + 1) := by
      unfold G
      rw [step]
      unfold Y D B selfWRBand selfWROddD selfWROddB
      ring
    have hY₀ : Y 1 = 0 := by simp [Y, selfWRBand, hf]
    have hJ (i : ℕ) : 2 * (i + 1) + 1 = J i := by unfold J; omega
    change 0 ≤ (∑ i ∈ range (n + 1), Y (2 * i + 1)) + _
    rw [sum_range_succ', Nat.mul_zero, Nat.zero_add, hY₀, add_zero]
    simp only [hJ, hY]
    exact h₀

end HarmonicMap
