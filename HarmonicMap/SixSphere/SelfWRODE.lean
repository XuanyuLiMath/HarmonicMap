module

public import HarmonicMap.Defs.SelfWR
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import HarmonicMap.SixSphere.SelfZonalDerivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Differential equation for the radial modes

III.4A.1, `main.tex` lines 13682–13706. For angular degree zero,
differentiate the weighted first derivative and eliminate the lower
mode by the three-term recurrence.
-/

open scoped ContDiff

public section

namespace HarmonicMap

/-- The normalized zonal polynomials are smooth, including at the poles. -/
theorem self_wr_smooth (j : ℕ) : ContDiff ℝ ∞ (selfZonal j) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    have h : selfZonal 0 = fun _ => 1 := by ext t; rw [selfZonal]
    rw [h]
    exact contDiff_const
  | one =>
    have h : selfZonal 1 = fun t => t / selfZonalC 0 := by ext t; rw [selfZonal]
    rw [h]
    exact contDiff_id.div_const _
  | more j h₀ h₁ =>
    have h : selfZonal (j + 2) = fun t =>
        (t * selfZonal (j + 1) t - selfZonalC j * selfZonal j t) / selfZonalC (j + 1) := by
      ext t
      rw [selfZonal]
    rw [h]
    exact ((contDiff_id.mul h₁).sub (contDiff_const.mul h₀)).div_const _

private theorem wr_lower_sq (j : ℕ) :
    (2 * (j : ℝ) + 5) * (2 * j + 3) * selfZonalLower j ^ 2 = j * ((j : ℝ) + 4) := by
  cases j with
  | zero => norm_num [selfZonalLower]
  | succ j =>
    rw [selfZonalLower, self_zonal_c_sq]
    push_cast
    rw [show 2 * ((j : ℝ) + 1) + 5 = 2 * j + 7 by ring,
      show 2 * ((j : ℝ) + 1) + 3 = 2 * j + 5 by ring]
    field_simp
    ring

private theorem wr_lower_deriv (j : ℕ) (t : ℝ) (ht : 1 - t ^ 2 ≠ 0) :
    HasDerivAt (fun z => (2 * (j : ℝ) + 5) * (selfZonalLower j * selfZonal (j - 1) z))
      (((j : ℝ) + 4) * (t * deriv (selfZonal j) t - j * selfZonal j t)) t := by
  have hl : HasDerivAt (fun z => selfZonalLower j * selfZonal (j - 1) z)
      ((((j : ℝ) + 4) * t * selfZonalLower j * selfZonal (j - 1) t -
        (2 * j + 3) * selfZonalLower j ^ 2 * selfZonal j t) / (1 - t ^ 2)) t := by
    cases j with
    | zero =>
      simp only [selfZonalLower, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0),
        sub_zero, zero_div]
      exact hasDerivAt_const _ _
    | succ j =>
      rw [Nat.succ_sub_one, selfZonalLower, Nat.cast_succ]
      refine ((self_zonal_derivative j t ht).const_mul (selfZonalC j)).congr_deriv ?_
      rw [← mul_div_assoc]
      congr 1
      linear_combination -((2 * (j : ℝ) + 5) * selfZonalC j) * self_zonal_step j t
  refine (hl.const_mul (2 * (j : ℝ) + 5)).congr_deriv ?_
  rw [← mul_div_assoc, div_eq_iff ht]
  have hd := (eq_div_iff ht).mp (self_zonal_derivative j t ht).deriv
  linear_combination -((j : ℝ) + 4) * t * hd - selfZonal j t * wr_lower_sq j

/-- The degree j equation with radial operator (1 − t²)∂² − 6t∂. -/
theorem self_wr_ode (j : ℕ) (t : ℝ) (ht : 1 - t ^ 2 ≠ 0) :
    HasDerivAt (deriv (selfZonal j))
      ((6 * t * deriv (selfZonal j) t - selfWRLambda j * selfZonal j t) / (1 - t ^ 2)) t := by
  have hs : HasDerivAt (fun z : ℝ => 1 - z ^ 2) (-2 * t) t := by
    simp only [sq]
    refine ((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_id' t).mul (hasDerivAt_id' t))).congr_deriv ?_
    ring
  have hp := (self_zonal_derivative j t ht).differentiableAt.hasDerivAt
  have h₂ : ContDiff ℝ 2 (selfZonal j) := (self_wr_smooth j).of_le (by simp)
  have hdd := (h₂.differentiable_deriv_two t).hasDerivAt
  have hw := (wr_lower_deriv j t ht).sub (((hasDerivAt_id' t).mul hp).const_mul (j : ℝ))
  have he := (hs.mul hdd).unique (hw.congr_of_eventuallyEq (by
    filter_upwards [hs.continuousAt.eventually_ne ht] with z hz
    dsimp only [Pi.mul_apply, Pi.sub_apply]
    rw [(self_zonal_derivative j z hz).deriv, mul_div_cancel₀ _ hz]
    ring))
  refine hdd.congr_deriv ((eq_div_iff ht).mpr ?_)
  unfold selfWRLambda
  linear_combination he

end HarmonicMap
