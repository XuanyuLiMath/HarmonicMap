module

public import HarmonicMap.SixSphere.SelfXYTwoInputs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scalar outputs in the high angular trace pairing

III.5B.2 of `main.tex`, (HT). The test field starts at degree four.
At that degree only the lowering term survives. From degree five on,
the full dual coefficient is at most 5/4.
-/

public section

namespace HarmonicMap

/-- The trace estimate on the scalar degrees seen by the high angular test. -/
theorem self_ht_trace_inputs {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p q : ℕ → V) (hp : p 2 = 0) (n : ℕ) (hn : 4 ≤ n) :
    let x := if 2 ≤ n then ((n : ℝ) - 1 + 0) • p (n - 2) else 0
    let y := (0 - ((n : ℝ) + 5)) • q n
    let E := if 2 ≤ n then selfXYRaise (n - 2) * ‖p (n - 2)‖ ^ 2 else 0
    ‖x + y‖ ^ 2 ≤ 1.25 * (E + selfXYLower n * ‖q n‖ ^ 2) := by
  rcases hn.eq_or_lt with h | h
  · subst n
    norm_num [hp, selfXYLower, norm_smul, Real.norm_eq_abs, mul_pow]
    linarith only [sq_nonneg ‖q 4‖]
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n from h)
  have hf : selfXYFactor n ≤ 1.25 := by
    unfold selfXYFactor
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    linarith only [hn', sq_nonneg ((n : ℝ) - 5)]
  intro x y E
  have hE : 0 ≤ E := by
    unfold E selfXYRaise
    split <;> positivity
  have hL : 0 ≤ selfXYLower n := by unfold selfXYLower; positivity
  exact (self_xy_two_inputs p q n (u := 0) le_rfl (by norm_num)).trans
    (mul_le_mul_of_nonneg_right hf (add_nonneg hE (mul_nonneg hL (sq_nonneg _))))

/-- Rounded trace coefficient after the bound on the direction d₁. -/
theorem self_ht_trace_rates : 2 * 2.82 * Real.sqrt 1.25 ≤ 6.306 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end HarmonicMap
