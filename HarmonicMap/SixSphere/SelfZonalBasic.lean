module

public import HarmonicMap.Defs.SelfZonal
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.Ring

/-!
# Recurrence for the positive zonal modes

III.2D.3, `main.tex` lines 11662–11776. The same recurrence fixes the
orientation of the modes and gives both entries of height multiplication.
-/

public section

namespace HarmonicMap

/-- The orientation of consecutive modes is fixed by a positive coefficient. -/
theorem self_zonal_c_pos (j : ℕ) : 0 < selfZonalC j := by
  unfold selfZonalC
  positivity

/-- Squared entry in the three-term recurrence. -/
theorem self_zonal_c_sq (j : ℕ) : selfZonalC j ^ 2 =
    ((j + 1 : ℝ) * (j + 5)) / ((2 * j + 5) * (2 * j + 7)) := by
  unfold selfZonalC
  exact Real.sq_sqrt (by positivity)

/-- Multiplication by height, including the constant mode. -/
theorem self_zonal_step (j : ℕ) (t : ℝ) : t * selfZonal j t =
    selfZonalC j * selfZonal (j + 1) t + selfZonalLower j * selfZonal (j - 1) t := by
  cases j with
  | zero =>
    rw [selfZonalLower, selfZonal, selfZonal, mul_div_cancel₀ _ (self_zonal_c_pos 0).ne']
    ring
  | succ j =>
    rw [selfZonalLower, Nat.succ_sub_one, selfZonal, mul_div_cancel₀ _ (self_zonal_c_pos _).ne']
    ring

/-- Each zonal mode is continuous on the full real line. -/
theorem self_zonal_continuous (j : ℕ) : Continuous (selfZonal j) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    have h : selfZonal 0 = fun _ => 1 := by ext t; rw [selfZonal]
    rw [h]
    exact continuous_const
  | one =>
    have h : selfZonal 1 = fun t => t / selfZonalC 0 := by ext t; rw [selfZonal]
    rw [h]
    exact continuous_id.div_const _
  | more j h₀ h₁ =>
    have h : selfZonal (j + 2) = fun t =>
        (t * selfZonal (j + 1) t - selfZonalC j * selfZonal j t) / selfZonalC (j + 1) := by
      ext t
      rw [selfZonal]
    rw [h]
    exact ((continuous_id.mul h₁).sub (continuous_const.mul h₀)).div_const _

end HarmonicMap
