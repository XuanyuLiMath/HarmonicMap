module

public import HarmonicMap.Defs.SelfWG
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform norm of the two parity pairings

III.4G.1 and III.4G.3 of `main.tex`, lines 15980–16010 and
16200–16203. The reflected coefficients share an upper bound
and the parallelogram law recovers the sum of the two masses.
-/

public section

namespace HarmonicMap

/-- The squared operator norm of the strong first-mode pairing is at most Q². -/
theorem self_wg_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E O : V) (x R l j a w : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hr : 0 ≤ R)
    (hl : 0 ≤ l) (ha : a ^ 2 = l * x) (hw : w ^ 2 ≤ selfWGRho x * R) :
    (62.5 * j) ^ 2 * (((a - w) ^ 2 * ‖E + O‖ ^ 2 + (-a - w) ^ 2 * ‖O - E‖ ^ 2) / 2) ≤
      (62.5 * j * (Real.sqrt l + 0.369 * Real.sqrt R)) ^ 2 * (‖E‖ ^ 2 + ‖O‖ ^ 2) := by
  have hρ : selfWGRho x ≤ 0.369 ^ 2 := by
    unfold selfWGRho
    linarith only [hx', mul_le_of_le_one_right hx hx']
  have ha' : |a| ≤ Real.sqrt l := by
    rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hl, ha]
    exact mul_le_of_le_one_right hl hx'
  have hw' : |w| ≤ 0.369 * Real.sqrt R := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, Real.sq_sqrt hr]
    exact hw.trans (mul_le_mul_of_nonneg_right hρ hr)
  let q := Real.sqrt l + 0.369 * Real.sqrt R
  have h (b : ℝ) (hb : |b| ≤ Real.sqrt l) : (b - w) ^ 2 ≤ q ^ 2 :=
    sq_le_sq.mpr ((abs_sub _ _).trans ((add_le_add hb hw').trans (le_abs_self q)))
  have hp : (‖E + O‖ ^ 2 + ‖O - E‖ ^ 2) / 2 = ‖E‖ ^ 2 + ‖O‖ ^ 2 := by
    rw [norm_sub_rev O E]
    linarith only [parallelogram_law_with_norm ℝ E O]
  rw [mul_pow (62.5 * j), mul_assoc ((62.5 * j) ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← hp, ← mul_div_assoc, mul_add]
  exact div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (h a ha') (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (h (-a) (by rwa [abs_neg])) (sq_nonneg _))) (by positivity)

end HarmonicMap
