module

public import HarmonicMap.SixSphere.SelfTargetRegularize
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Ring

/-!
# Passing to a quadratic radial profile

III.2A.2, `main.tex` lines 10594–10602, and III.2B.3, lines 11128–11139.
The fourth-root regularization gives a uniform majorant with one inverse
radius. At each nonpolar height the coefficient converges to the one
for the profile r² d(z).
-/

open Filter
open scoped Topology

public section

namespace HarmonicMap

/-- The regularized contraction is controlled by an inverse radius. -/
theorem self_target_majorant {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (A B C : ℝ) :
    ‖(A - (3 - s ^ 2 / (s ^ 2 + ε)) * B + C) /
      Real.sqrt (Real.sqrt (s ^ 2 + ε))‖ ≤
        (|A| + 3 * |B| + |C|) / Real.sqrt s := by
  obtain ⟨hr, hp, hq⟩ := self_target_regularize_bound hs.le hε
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine div_le_div₀ (by positivity) ?_ (Real.sqrt_pos.mpr hs) hr
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  rw [sub_eq_add_neg A]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_neg, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

/-- Limit at a nonpolar height as the regularization decreases to zero. -/
theorem self_target_limit {s : ℝ} (hs : 0 < s) (A B C : ℝ) :
    Tendsto (fun ε : ℝ => (A - (3 - s ^ 2 / (s ^ 2 + ε)) * B + C) /
      Real.sqrt (Real.sqrt (s ^ 2 + ε))) (𝓝[>] 0)
      (𝓝 ((A - 2 * B + C) / Real.sqrt s)) := by
  have h : ContinuousAt (fun ε : ℝ => (A - (3 - s ^ 2 / (s ^ 2 + ε)) * B + C) /
      Real.sqrt (Real.sqrt (s ^ 2 + ε))) 0 := by
    fun_prop (disch := positivity)
  simpa only [add_zero, Real.sqrt_sq hs.le, div_self (show s ^ 2 ≠ 0 by positivity),
    show (3 : ℝ) - 1 = 2 by norm_num] using h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto

end HarmonicMap
