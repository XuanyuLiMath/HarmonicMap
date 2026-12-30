module

public import HarmonicMap.Defs.DirStep
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-!
# Cost of a projected pairing

III.3B.2–3, `main.tex` lines 12213–12285. Only the projection
onto the test degree contributes. The squared estimate works
even if the budget for the test input vanishes.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Squared pairing estimate with the projection performed on the left. -/
theorem self_odd_pair_sq (j : ℕ) (F W : Fin 7 → 𝓛)
    (hW : ∀ i, W i ∈ sphericalHarmonic 6 j) :
    (∑ i, ⟪F i, W i⟫) ^ 2 ≤
      (∑ i, ‖(sphericalHarmonic 6 j).starProjection (F i)‖ ^ 2) * ∑ i, ‖W i‖ ^ 2 := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => sq_nonneg _) (fun i _ => sq_nonneg _) fun i _ => ?_
  have he := Submodule.starProjection_inner_eq_zero (F i) (W i) (hW i)
  rw [inner_sub_left, sub_eq_zero] at he
  rw [he, ← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- Pay a specified nonnegative cost on each partner. -/
theorem self_odd_young {c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ a * b) :
    2 * c ≤ a + b := by
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  linarith only [hc, sq_nonneg (a - b)]

/-- Given a positive charge on the test input, the reciprocal charge
multiplies the bound on the squared raising norm. -/
theorem self_odd_charge {d K n n' c : ℝ} (hd : 0 < d) (hn : 0 ≤ n) (hn' : 0 ≤ n')
    (hK : 0 ≤ K) (hc : c ^ 2 ≤ K * n * n') :
    2 * c ≤ K / d * n + d * n' := by
  refine self_odd_young (mul_nonneg (div_nonneg hK hd.le) hn) (mul_nonneg hd.le hn')
    (hc.trans_eq ?_)
  rw [← mul_assoc, mul_right_comm (K / d) n d, div_mul_cancel₀ _ hd.ne']

end HarmonicMap
