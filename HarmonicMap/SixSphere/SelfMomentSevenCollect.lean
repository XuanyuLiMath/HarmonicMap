module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# The three leading terms in the parity sum

III.3E.4, `main.tex` lines 13309–13339. Insert the eigenvalue
differences −6, 8 and −10 and collect the trace and trace-free parts.
-/

open Finset

public section

namespace HarmonicMap

/-- Subtraction of the three diagonal pairings gives (M.7). -/
theorem self_moment_seven_collect (α μ b B t d : Fin 6 → ℝ)
    (o c : ℝ) (hB : ∑ i, B i = 0) :
    let ρ := (∑ i, α i) / 6
    let M := fun i => α i - ρ
    let X := fun i => α i / 7
    let Y := fun i => -(α i) / 84
    let Z := fun i => c * (o + B i)
    let A := -6 * (∑ i, X i) * (∑ i, t i * μ i) +
      ∑ i, ((8 - -6) * t i + -7 * d i) * μ i * X i
    let L := 8 * (∑ i, Y i) * (∑ i, t i * b i) +
      ∑ i, ((8 - 8) * t i + 0 * d i) * b i * Y i
    let R := -10 * (∑ i, Z i) * (∑ i, t i * b i) +
      ∑ i, ((8 - -10) * t i + 9 * d i) * b i * Z i
    (-(A + L + R) = ∑ i, (ρ * t i * (22 * μ i / 7 + 4 * b i / 7) -
      2 * t i * M i * μ i + d i * (ρ + M i) * μ i +
      c * (o * (42 * t i - 9 * d i) - B i * (18 * t i + 9 * d i)) * b i)) := by
  intro ρ M X Y Z A L R
  have hx : ∑ i, X i = 6 * ρ / 7 := by simp only [X, ρ, ← sum_div]; ring
  have hy : ∑ i, Y i = -(6 * ρ) / 84 := by
    simp only [Y, ρ, ← sum_div, sum_neg_distrib]
    ring
  have hz : ∑ i, Z i = c * (6 * o) := by
    simp only [Z, ← mul_sum, sum_add_distrib, hB, add_zero, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  unfold A L R
  rw [hx, hy, hz]
  simp only [mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold M X Y Z
  ring

end HarmonicMap
