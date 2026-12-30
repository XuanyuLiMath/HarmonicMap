module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The odd degree-one charge

III.4G.2 of `main.tex`, lines 16126–16148. Replacing the shifted
energy by its lower bound leaves a quadratic in the translation
budget. The discriminant test controls its positive linear term.
-/

public section

namespace HarmonicMap

/-- The odd comparison for each row of (WH14) and (WH16). -/
theorem self_wg_odd (X Y L b p s P : ℝ) (hy : 0 ≤ Y) (hl : 0 ≤ L)
    (hb : 2 ≤ b) (hp : 0 ≤ p) (h : p ≤ P) (hs : 0.69 * p ≤ s)
    (hn : 0 ≤ X * p - Y * p ^ 2)
    (hd : (max 0 (X - L - 4.14 - 0.69 * b)) ^ 2 ≤ 4 * b * (Y + 0.69 * (L + 4.14))) :
    max 2 ((X * p - Y * p ^ 2) / (1 + s)) - L * P - 6 * s ≤ b := by
  have hb' : 0 ≤ b := by linarith only [hb]
  have hL := mul_le_mul_of_nonneg_left h hl
  rw [sub_le_iff_le_add, sub_le_iff_le_add]
  apply max_le
  · linarith only [hb, hL, mul_nonneg hl hp, hs, hp]
  have hq : (X - L - 4.14 - 0.69 * b) * p ≤ b + (Y + 0.69 * (L + 4.14)) * p ^ 2 := by
    refine (mul_le_mul_of_nonneg_right (le_max_right 0 _) hp).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg p),
      sq_nonneg (b - (Y + 0.69 * (L + 4.14)) * p ^ 2)]
  have hpos : 0 < 1 + 0.69 * p := by positivity
  refine (div_le_div_of_nonneg_left hn hpos (add_le_add le_rfl hs)).trans ?_
  refine le_trans (b := b + (L + 4.14) * p) ?_ (by linarith only [hs, hL])
  rw [div_le_iff₀ hpos]
  linarith only [hq]

end HarmonicMap
