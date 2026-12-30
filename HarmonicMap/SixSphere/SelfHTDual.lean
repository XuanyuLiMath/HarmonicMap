module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual coefficients of the angular derivative in (HT)

III.5B.2 of `main.tex`, lines 16780–16808. The first two output
degrees receive only the lowering term. The ratio of angular energy
to mass controls the proportion of odd inputs in the smaller range.
-/

public section

namespace HarmonicMap

/-- The full sum of dual weights and the parity bounds after restriction to the tail. -/
theorem self_ht_dual (i : ℕ) (hi : 2 ≤ i) :
    let j := (i : ℝ)
    let A := j * (j + 1) / ((2 * j + 6) * (j + 4))
    let B := (j + 6) * (j + 5) / ((2 * j + 6) * (j + 2))
    A + B = 1 + 12 / ((j + 2) * (j + 4)) ∧
      (if i < 4 then 0 else A) + B ≤ (if Even i then 1.4 else 1.2) := by
  intro j A B
  have hj : 0 ≤ j := Nat.cast_nonneg i
  have he : A + B = 1 + 12 / ((j + 2) * (j + 4)) := by
    unfold A B
    field_simp
    ring
  refine ⟨he, ?_⟩
  by_cases h : i < 5
  · unfold A B j
    interval_cases i <;> norm_num [Nat.even_iff]
  have h₅ : (5 : ℝ) ≤ j := by
    unfold j
    exact_mod_cast (le_of_not_gt h)
  have ht : 12 / ((j + 2) * (j + 4)) ≤ 0.2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h₅, sq_nonneg (j - 5)]
  rw [ite_eq_right (show ¬i < 4 by omega), he]
  split <;> linarith only [ht]

/-- When the angular quotient is at most 34, the opposite-parity test costs at most 4/3. -/
theorem self_ht_dual_mass (e o : ℝ) (he : 0 ≤ e) (ho : 0 ≤ o)
    (h : 32 * e + 45 * o ≤ 34 * (e + o)) :
    o ≤ 2 / 13 * (e + o) ∧ 1.2 * e + 1.4 * o ≤ 4 / 3 * (e + o) := by
  constructor
  · linarith only [h]
  · linarith only [add_nonneg he ho, h]

end HarmonicMap
