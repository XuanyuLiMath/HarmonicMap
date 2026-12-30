module

public import HarmonicMap.SixSphere.SelfRENorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The centered strong amplitudes

III.3A.3 and III.3D.1, `main.tex` lines 12069–12139 and 12915–12956.
The variance and the pointwise identity also hold at zero spread.
-/

open Finset

public section

namespace HarmonicMap

/-- Variance and centered squares, shared by (RE14) and (FI3). -/
theorem self_re_spread_center (a δ : Fin 6 → ℝ) {y : ℝ}
    (hδ : ∑ i, δ i = 0) (ha : ∀ i, a i ^ 2 = y + δ i) :
    let S := ∑ i, a i
    let t := fun i => a i - S / 6
    let n := ∑ i, t i ^ 2
    (∑ i, t i) = 0 ∧ S ^ 2 = 36 * y - 6 * n ∧
      ∀ i, δ i = S / 3 * t i + t i ^ 2 - n / 6 := by
  intro S t n
  have he (i) : t i ^ 2 = y + δ i - S / 3 * a i + S ^ 2 / 36 := by
    unfold t
    rw [sub_sq, ha]
    ring
  have hS : S ^ 2 = 36 * y - 6 * n := by
    simp only [n, he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hδ, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    unfold S
    ring
  refine ⟨?_, hS, fun i => ?_⟩
  · simp only [t, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    unfold S
    ring
  · rw [he]
    unfold t
    linarith only [hS]

end HarmonicMap
