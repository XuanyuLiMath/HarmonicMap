module

public import HarmonicMap.SixSphere.SelfWJEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak contributions from angular degree four

III.4E.2 of `main.tex`. The degree-four diagonal and
the remaining angular eigenvalues absorb the weak terms of
(AW3) and the first line of (4C.5).
-/

public section

namespace HarmonicMap

/-- The high weak costs leave the coefficients used for the neighboring pairs. -/
theorem self_wh_high_weak {v : ℕ → ℝ} (hv : ∀ n, 0 ≤ v n) (hs : Summable v) :
    let d := fun n : ℕ => (n : ℝ) * (n + 4) * v n
    Summable d →
    46 * v 4 + (∑' i, 1.5 * (((i + 4 : ℕ) : ℝ) + 1) * (((i + 4 : ℕ) : ℝ) + 5) *
      v (i + 4 + 1)) + 5 * (∑' i, v (i + 4)) + 15.15 * (∑' i, v (i + 4)) +
      27.5 * v 4 + 45 * (∑' i, v (i + 5)) ≤ ∑' i, 3 * d (i + 4) := by
  intro d hd
  have hs₄ := (summable_nat_add_iff 4).mpr hs
  have hs₅ := (summable_nat_add_iff 5).mpr hs
  have hd₄ := (summable_nat_add_iff 4).mpr hd
  have hd₅ := (summable_nat_add_iff 5).mpr hd
  have h (i : ℕ) : 65.15 * v (i + 5) ≤ 1.5 * d (i + 5) := by
    have he : (65.15 : ℝ) ≤ 1.5 * ((i + 5 : ℕ) : ℝ) * (((i + 5 : ℕ) : ℝ) + 4) := by
      push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]
    unfold d
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right he (hv _)
  have ht := (hs₅.mul_left 65.15).tsum_le_tsum h (hd₅.mul_left 1.5)
  rw [tsum_mul_left, tsum_mul_left] at ht
  have he (i : ℕ) : 1.5 * (((i + 4 : ℕ) : ℝ) + 1) * (((i + 4 : ℕ) : ℝ) + 5) *
      v (i + 4 + 1) = 1.5 * d (i + 5) := by
    unfold d
    rw [show i + 4 + 1 = i + 5 by rfl]
    push_cast
    ring
  simp_rw [he]
  rw [tsum_mul_left, tsum_mul_left, hs₄.tsum_eq_zero_add, hd₄.tsum_eq_zero_add]
  have h₄ : d 4 = 32 * v 4 := by norm_num [d]
  change 46 * v 4 + 1.5 * (∑' i, d (i + 5)) + 5 * (v 4 + ∑' i, v (i + 5)) +
    15.15 * (v 4 + ∑' i, v (i + 5)) + 27.5 * v 4 + 45 * (∑' i, v (i + 5)) ≤
      3 * (d 4 + ∑' i, d (i + 5))
  linarith only [ht, hv 4, h₄]

end HarmonicMap
