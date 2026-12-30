module

public import HarmonicMap.SixSphere.SelfWHEightMatrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cost of the odd source in angular degree one

III.4F.2, (WH8) of `main.tex` lines 15750–15797. Complete the two
squares after extracting the common factor of the degree-three
and tail charges. The source matrix controls the remaining cost.
-/

public section

namespace HarmonicMap

private theorem wh_eight_cost (A B σ Y p q : ℝ) (hs : 0 ≤ σ)
    (h : A ^ 2 / 360 + B ^ 2 / 600 ≤ σ * Y ^ 2) :
    (A * p + B * q) / Real.sqrt 6 ≤ (15 + 8 * σ) * p ^ 2 + (25 + 13.25 * σ) * q ^ 2 +
      σ / (1 + 0.53 * σ) * Y ^ 2 := by
  let w := 1 + 0.53 * σ
  have hw : 0 < w := by unfold w; positivity
  have hp := sq_nonneg (30 * w * p - A / Real.sqrt 6)
  have hq := sq_nonneg (50 * w * q - B / Real.sqrt 6)
  rw [sub_sq, div_pow, Real.sq_sqrt (by norm_num)] at hp hq
  rw [div_mul_eq_mul_div σ, add_div, mul_div_right_comm A p, mul_div_right_comm B q,
    ← sub_le_iff_le_add', le_div_iff₀ hw]
  have he := mul_nonneg (mul_nonneg hw.le hs) (sq_nonneg p)
  unfold w at hp hq he ⊢
  linarith only [hp, hq, he, h]

/-- The two odd source pairings satisfy (WH8) for any admissible moment budget. -/
theorem self_wh_eight (X V b v σ p q : ℝ) (hb : 0 ≤ b) (hv : 0 ≤ v)
    (hs : 12 * X ^ 2 + 160 * V ^ 2 ≤ σ) :
    (((29 * X + 142 * V) * b + (50 * X + 65 * V) * v) * p +
      ((51 * X + 33 * V) * b + (31 * X + 60 * V) * v) * q) / Real.sqrt 6 ≤
      (15 + 8 * σ) * p ^ 2 + (25 + 13.25 * σ) * q ^ 2 +
        σ / (1 + 0.53 * σ) * (Real.sqrt 0.8 * b + Real.sqrt 0.83 * v) ^ 2 := by
  have hσ : 0 ≤ σ := le_trans (by positivity) hs
  exact wh_eight_cost _ _ σ _ p q hσ ((self_wh_eight_matrix X V b v hb hv).trans
    (mul_le_mul_of_nonneg_right hs (sq_nonneg _)))

end HarmonicMap
