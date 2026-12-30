module

public import HarmonicMap.Defs.SelfXY
public import HarmonicMap.SixSphere.SelfXYTwoScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar contraction in (XY2)

III.4C.1, `main.tex` lines 14603–14625. Use the angular energy
on the two input degrees before applying the coordinate multiplier.
The constant vector component has already been subtracted.
-/

public section

namespace HarmonicMap

private theorem xy_cauchy {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p q : V) (a b : ℝ) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ‖a • p + b • q‖ ^ 2 ≤ (a ^ 2 / A + b ^ 2 / B) * (A * ‖p‖ ^ 2 + B * ‖q‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, ← sq_abs a, ← sq_abs b]
  field_simp
  linarith only [sq_nonneg (A * |b| * ‖p‖ - B * |a| * ‖q‖)]

private theorem xy_lower_weight (n : ℕ) (u : ℝ) :
    (u - ((n : ℝ) + 5)) ^ 2 / selfXYLower n =
      ((n : ℝ) + 4) * (n + 5 - u) ^ 2 / ((2 * n + 4) * (n + 1) * (n + 5)) := by
  unfold selfXYLower
  field_simp
  ring

private theorem xy_raise_weight (i : ℕ) (u : ℝ) :
    let n := ((i + 2 : ℕ) : ℝ)
    (n - 1 + u) ^ 2 / selfXYRaise i =
      n * (n - 1 + u) ^ 2 / ((2 * n + 4) * (n - 1) * (n + 3)) := by
  dsimp only [selfXYRaise]
  push_cast
  rw [show (i : ℝ) + 2 - 1 = i + 1 by ring]
  field_simp
  ring

/-- The scalar mode estimate before multiplication by the fixed coordinate. -/
theorem self_xy_two_inputs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p q : ℕ → V) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 2.27) :
    let x := if 2 ≤ n then ((n : ℝ) - 1 + u) • p (n - 2) else 0
    let y := (u - ((n : ℝ) + 5)) • q n
    let E := if 2 ≤ n then selfXYRaise (n - 2) * ‖p (n - 2)‖ ^ 2 else 0
    ‖x + y‖ ^ 2 ≤ selfXYFactor n * (E + selfXYLower n * ‖q n‖ ^ 2) := by
  intro x y E
  have hs := self_xy_two_scalar n u hu hu'
  have hb : 0 < selfXYLower n := by unfold selfXYLower; positivity
  unfold x y E
  dsimp only at hs
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn, ite_eq_left hn]
    rw [ite_eq_left hn] at hs
    have ha : 0 < selfXYRaise (n - 2) := by unfold selfXYRaise; positivity
    refine (xy_cauchy _ _ _ _ ha hb).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hr := xy_raise_weight (n - 2) u
    rw [Nat.sub_add_cancel hn] at hr
    rw [hr, xy_lower_weight]
    exact hs
  · rw [ite_eq_right hn, ite_eq_right hn]
    rw [ite_eq_right hn] at hs
    have h := xy_cauchy (0 : V) (q n) 0 (u - ((n : ℝ) + 5)) (A := 1) zero_lt_one hb
    rw [smul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div,
      xy_lower_weight] at h
    exact h.trans (mul_le_mul_of_nonneg_right hs (by positivity))

end HarmonicMap
