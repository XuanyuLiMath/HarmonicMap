module

public import HarmonicMap.SixSphere.SelfMomentElevenSym
import HarmonicMap.SixSphere.SelfMomentSevenDirection
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace part of the cubic center against angular quadratics

III.3E.6, `main.tex` lines 13543–13555. The trace vanishes
row by row. Retain the sign in 18t + 9d before applying the
two-moment normalization.
-/

open Finset

public section

namespace HarmonicMap

/-- A constant shift contracts against a single column of the matrix in each row. -/
theorem self_moment_eleven_isotropic (b v : Fin 6 → ℝ)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    (E : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, E r i j = E r j i) (ht : ∀ r, (∑ i, E r i i) = 0) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    |∑ r, ∑ i, (-10 * t r * E r i i +
      ((8 * t i + 9 * d i) - -10 * t i) * E r i r)| ≤
      21 * Real.sqrt (∑ r, ∑ i, ∑ j, E r i j ^ 2) := by
  intro t d
  let w := fun i => 6.3 * b i + 144 * v i
  have he (i) : (8 * t i + 9 * d i) - -10 * t i = w i := by unfold t d w; ring
  have hw : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hc : Real.sqrt (10 / 3) * Real.sqrt (∑ i, w i ^ 2) ≤ 21 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10 / 3), Real.sq_sqrt hw]
    exact (mul_le_mul_of_nonneg_left (self_moment_seven_combination b v hn 6.3 144)
      (by norm_num : (0 : ℝ) ≤ 10 / 3)).trans (by norm_num)
  simp only [he, sum_add_distrib, ← mul_sum, ht, mul_zero, zero_add]
  exact (self_moment_eleven_sym E hs ht w).trans
    (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

end HarmonicMap
