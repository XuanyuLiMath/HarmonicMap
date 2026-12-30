module

public import HarmonicMap.Defs.SelfChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar weights for the transverse chains

III.2C.3, `main.tex` lines 11380–11393 and 11436–11438. The squared
weights satisfy the angular ladder recurrence even at the first step
of a chain, where the incoming coefficient vanishes.
-/

public section

namespace HarmonicMap

/-- Every upward step from a present scalar mode has positive weight. -/
theorem self_chain_pos {i p : ℕ} (hp : p ≤ i) : 0 < selfChainWeight i p := by
  have hp' : (p : ℝ) ≤ i := by exact_mod_cast hp
  have h : 0 < (i : ℝ) + 1 - p := sub_pos.mpr (hp'.trans_lt (lt_add_one _))
  unfold selfChainWeight
  positivity

/-- The scalar recurrence includes the primitive of degree i + 1. -/
theorem self_chain_recurrence {i p : ℕ} (hp : p ≤ i + 1) :
    (2 * (i : ℝ) + 8) * selfChainWeight (i + 1) p ^ 2 =
      1 + (2 * (i : ℝ) + 4) * selfChainWeight i p ^ 2 := by
  have hp' : (p : ℝ) ≤ (i : ℝ) + 1 := by exact_mod_cast hp
  have h₀ := sub_nonneg.mpr hp'
  have h₁ : 0 < (i : ℝ) + 1 + 1 - p := sub_pos.mpr (hp'.trans_lt (lt_add_one _))
  unfold selfChainWeight
  push_cast
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- The constant harmonic starts the first chain with squared weight one sixth. -/
theorem self_chain_zero : 6 * selfChainWeight 0 0 ^ 2 = 1 := by
  rw [selfChainWeight, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The largest upward coefficient occurs at transverse degree zero. -/
theorem self_chain_max (i p : ℕ) : selfChainWeight i p ≤ selfChainWeight i 0 := by
  unfold selfChainWeight
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Nat.cast_zero]
  linarith only [Nat.cast_nonneg (α := ℝ) p, sq_nonneg (p : ℝ)]

end HarmonicMap
