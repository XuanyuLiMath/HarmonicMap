module

public import HarmonicMap.Defs.Harmonics
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scalar and skew terms on the odd tail

III.3B.1–2, `main.tex` lines 12192–12219. Bound the scalar multiplier
pointwise and the two skew deductions at degrees at least nine. At
degree seven the remaining coefficient controls the pair with five.
-/

open Finset

public section

namespace HarmonicMap

/-- Pointwise upper bound for the scalar multiplier on the unit sphere. -/
theorem self_odd_xi {δ a : Fin 6 → ℝ} {z : ℝ} (hd : ∀ i, |δ i| < 0.587)
    (ha : (∑ i, a i ^ 2) + z ^ 2 = 1) :
    11.5 * (z ^ 2 - 1 / 7) - 18 * (∑ i, δ i * a i ^ 2) ≤ 6 * 11.5 / 7 := by
  have h : -0.587 * (∑ i, a i ^ 2) ≤ ∑ i, δ i * a i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (abs_lt.mp (hd i)).1.le (sq_nonneg _)
  have hp : 0 ≤ ∑ i, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h, hp, ha]

/-- Cost per partner of the skew term of degree j. -/
theorem self_odd_skew (j : ℕ) :
    16 * (2 * (j : ℝ) + 7) / 9 * Real.sqrt (7 / 2) ≤ 3.33 * (2 * (j : ℝ) + 7) := by
  have h : Real.sqrt (7 / 2) ≤ 1.871 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hp : 0 ≤ 2 * (j : ℝ) + 7 := by positivity
  linarith only [hp, mul_le_mul_of_nonneg_left h hp]

/-- From degree nine the diagonal pays both adjacent skew deductions. -/
theorem self_odd_tail (j : ℕ) (hj : 9 ≤ j) :
    3.33 * (4 * (j : ℝ) + 10) ≤ 2.33 * sphericalEigenvalue 6 j - 47.78 := by
  have h : (9 : ℝ) ≤ j := by exact_mod_cast hj
  unfold sphericalEigenvalue
  push_cast
  linarith only [h, sq_nonneg ((j : ℝ) - 9)]

/-- The degree-five diagonal, degree-seven reserve, and cost of the first tail pair. -/
theorem self_odd_seven :
    let E := fun j => 2.33 * sphericalEigenvalue 6 j - 47.78
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let G := (63 : ℝ) * 7 * 6 / (2 * (2 * 7 + 3) * (2 * 7 + 5))
    E 5 = 68.72 ∧ 78 < E 7 - h 7 * Real.sqrt (7 / 2) ∧ G * (2 / 3) * (h 5) ^ 2 / 78 < 32.1 := by
  intro E h G
  refine ⟨by norm_num [E, sphericalEigenvalue], ?_, by norm_num [G, h]⟩
  have hs := self_odd_skew 7
  dsimp only [E, h, sphericalEigenvalue]
  push_cast at hs ⊢
  linarith only [hs]

end HarmonicMap
