module

public import HarmonicMap.SixSphere.SelfZonalBasic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Derivatives of the orthonormal zonal polynomials

III.2D.3, `main.tex` lines 11662–11776. Differentiate the three-term
recurrence while tracking the weighted lower mode. Its coefficient
vanishes at degree zero.
-/

public section

namespace HarmonicMap

private theorem zonal_derivative_coeff (j : ℕ) :
    1 + (2 * (j : ℝ) + 3) * selfZonalLower j ^ 2 =
      (2 * (j : ℝ) + 7) * selfZonalC j ^ 2 := by
  cases j with
  | zero => norm_num [selfZonalLower, self_zonal_c_sq]
  | succ j =>
    rw [selfZonalLower, self_zonal_c_sq, self_zonal_c_sq]
    push_cast
    rw [show 2 * ((j : ℝ) + 1) + 3 = 2 * j + 5 by ring,
      show 2 * ((j : ℝ) + 1) + 7 = 2 * j + 9 by ring,
      show 2 * ((j : ℝ) + 1) + 5 = 2 * j + 7 by ring]
    field_simp
    ring

private theorem zonal_derivative_pair (j : ℕ) (t : ℝ) (ht : 1 - t ^ 2 ≠ 0) :
    HasDerivAt (selfZonal j)
      (((2 * (j : ℝ) + 5) * selfZonalLower j * selfZonal (j - 1) t -
        (j : ℝ) * t * selfZonal j t) / (1 - t ^ 2)) t ∧
    HasDerivAt (fun z => selfZonalLower j * selfZonal (j - 1) z)
      ((((j : ℝ) + 4) * t * selfZonalLower j * selfZonal (j - 1) t -
        (2 * j + 3) * selfZonalLower j ^ 2 * selfZonal j t) / (1 - t ^ 2)) t := by
  induction j with
  | zero =>
    have h₀ : selfZonal 0 = fun _ => 1 := by funext z; rw [selfZonal]
    simp only [Nat.zero_sub, h₀, selfZonalLower, Nat.cast_zero, zero_mul, mul_zero,
      zero_pow (by decide : 2 ≠ 0), sub_zero, zero_div]
    exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩
  | succ j ih =>
    have hc := (self_zonal_c_pos j).ne'
    rw [Nat.succ_sub_one, selfZonalLower, Nat.cast_succ]
    constructor
    · have hd := (((hasDerivAt_id' t).mul ih.1).sub ih.2).div_const (selfZonalC j)
      refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_)).congr_deriv ?_
      · intro z
        dsimp only [Pi.sub_apply, Pi.mul_apply]
        rw [self_zonal_step j z, add_sub_cancel_right, mul_div_cancel_left₀ _ hc]
      · apply (div_eq_div_iff hc ht).mpr
        rw [sub_mul, add_mul, mul_assoc t, div_mul_cancel₀ _ ht, div_mul_cancel₀ _ ht]
        linear_combination selfZonal j t * zonal_derivative_coeff j -
          ((j : ℝ) + 1) * t * self_zonal_step j t
    · refine (ih.1.const_mul (selfZonalC j)).congr_deriv ?_
      rw [← mul_div_assoc]
      congr 1
      linear_combination -((2 * (j : ℝ) + 5) * selfZonalC j) * self_zonal_step j t

/-- The first derivative of the degree j zonal polynomial away from the poles. -/
theorem self_zonal_derivative (j : ℕ) (t : ℝ) (ht : 1 - t ^ 2 ≠ 0) :
    HasDerivAt (selfZonal j)
      (((2 * (j : ℝ) + 5) * selfZonalLower j * selfZonal (j - 1) t -
        (j : ℝ) * t * selfZonal j t) / (1 - t ^ 2)) t :=
  (zonal_derivative_pair j t ht).1

end HarmonicMap
