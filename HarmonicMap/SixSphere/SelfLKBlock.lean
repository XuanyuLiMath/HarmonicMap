module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two low modes and their inverse

III.6B.2 of `main.tex`, (EV6). Reserve `L` for the quadratic mode
before completing the square. In the inverse bound only the constant
mode needs a possible increment over the common coefficient.
-/

public section

namespace HarmonicMap

/-- Lower bound on the low block and upper bound on its inverse in (EV6). -/
theorem self_lk_block {A P E L : ℝ} (hl : 0 < L) (he : L < E)
    (ha : P ^ 2 / (E - L) < A) (x y : ℝ) :
    let d := A - P ^ 2 / (E - L)
    0 < d ∧ 0 < A * E - P ^ 2 ∧
      d * x ^ 2 + L * y ^ 2 ≤ A * x ^ 2 + 2 * P * x * y + E * y ^ 2 ∧
      (E * x ^ 2 - 2 * P * x * y + A * y ^ 2) / (A * E - P ^ 2) ≤
        L⁻¹ * (x ^ 2 + y ^ 2) + max (d⁻¹ - L⁻¹) 0 * x ^ 2 := by
  intro d
  have h := sub_pos.mpr he
  have hd : 0 < d := sub_pos.mpr ha
  have hA : A = d + P ^ 2 / (E - L) := (sub_add_cancel _ _).symm
  have hdet : 0 < A * E - P ^ 2 := by
    have hp : 0 < A := lt_of_le_of_lt (by positivity) ha
    linarith only [(div_lt_iff₀ h).mp ha, mul_pos hp hl]
  refine ⟨hd, hdet, ?_, ?_⟩
  · rw [← sub_nonneg, hA]
    exact (div_nonneg (sq_nonneg (P * x + (E - L) * y)) h.le).trans_eq (by
      field_simp
      ring)
  calc
    _ ≤ d⁻¹ * x ^ 2 + L⁻¹ * y ^ 2 := by
      rw [div_le_iff₀ hdet, ← sub_nonneg, hA]
      exact (div_nonneg (sq_nonneg (P * L * x + d * (E - L) * y))
        (show 0 ≤ d * L * (E - L) by positivity)).trans_eq (by
          field_simp
          ring)
    _ = L⁻¹ * (x ^ 2 + y ^ 2) + (d⁻¹ - L⁻¹) * x ^ 2 := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg x)) _

end HarmonicMap
