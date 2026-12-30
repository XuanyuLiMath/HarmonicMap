module

public import HarmonicMap.Defs.SelfFO
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The final odd average comparison

III.5F.5 of `main.tex`. Tangents at 0.125, 0.40 and 0.60 bound the
sum of the two fractions up to the change of branch at 12/13. From
there on a tangent at 1.5 suffices for the remaining fraction.
-/

public section

namespace HarmonicMap

private theorem os_average_tangent {g a b t : ℝ} (hg : 0 ≤ g) (ha : 0 < a)
    (hb : 0 < b) (ht : 0 ≤ t) :
    g * (1 / (a + b * g)) ≤ (a * g + b * t ^ 2) / (a + b * t) ^ 2 := by
  rw [← mul_div_assoc, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (mul_pos ha hb).le (sq_nonneg (g - t))]

private theorem os_average_low {g : ℝ} (hg : 0 ≤ g) (h : g ≤ 12 / 13) :
    g * (1 / (0.014 + 0.009 * g) + 1 / (0.018 + 0.013 * g)) ≤ 4 * selfFOH g := by
  have ht (t : ℝ) (ht : 0 ≤ t) :=
    add_le_add (os_average_tangent (a := 0.014) (b := 0.009) hg (by norm_num) (by norm_num) ht)
      (os_average_tangent (a := 0.018) (b := 0.013) hg (by norm_num) (by norm_num) ht)
  rw [mul_add]
  unfold selfFOH
  by_cases h₁ : g < 0.20
  · refine (ht 0.125 (by norm_num)).trans ?_
    rw [ite_eq_left h₁]
    norm_num
    split
    · linarith
    split <;> linarith
  rw [ite_eq_right (show ¬g < 0.08 by linarith only [h₁]),
    ite_eq_right (show ¬g < 0.125 by linarith only [h₁]), ite_eq_right h₁]
  by_cases h₂ : g < 0.60
  · refine (ht 0.40 (by norm_num)).trans ?_
    rw [ite_eq_left h₂]
    norm_num
    split <;> linarith
  rw [ite_eq_right (show ¬g < 0.40 by linarith only [h₂]), ite_eq_right h₂,
    ite_eq_left (show g < 1 by linarith only [h])]
  refine (ht 0.60 (by norm_num)).trans ?_
  norm_num
  linarith only [h₂]

private theorem os_average_high {g : ℝ} (hg : 0 ≤ g) (h : 12 / 13 ≤ g) :
    g * (1 / (0.014 + 0.009 * g) + 1 / 0.030) ≤ 4 * selfFOH g := by
  rw [mul_add]
  refine (add_le_add (os_average_tangent (a := 0.014) (b := 0.009) (t := 1.5)
    hg (by norm_num) (by norm_num) (by norm_num)) le_rfl).trans ?_
  unfold selfFOH
  rw [ite_eq_right (show ¬g < 0.08 by linarith only [h]),
    ite_eq_right (show ¬g < 0.125 by linarith only [h]),
    ite_eq_right (show ¬g < 0.20 by linarith only [h]),
    ite_eq_right (show ¬g < 0.40 by linarith only [h]),
    ite_eq_right (show ¬g < 0.60 by linarith only [h])]
  norm_num
  split <;> linarith

/-- The piecewise affine allowance in (FO3) covers both costs in (5E.2). -/
theorem self_os_average {g : ℝ} (hg : 0 ≤ g) :
    g / 4 * (1 / (0.014 + 0.009 * g) + max (1 / (0.018 + 0.013 * min g 3)) (1 / 0.030)) ≤
      selfFOH g := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm (selfFOH g)]
  rcases le_total g (12 / 13) with h | h
  · have hm : 1 / 0.030 ≤ 1 / (0.018 + 0.013 * g) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [h])
    rw [min_eq_left (show g ≤ 3 by linarith only [h]), max_eq_left hm]
    exact os_average_low hg h
  · have hl : 12 / 13 ≤ min g 3 := le_min h (by norm_num)
    have hm : 1 / (0.018 + 0.013 * min g 3) ≤ 1 / 0.030 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hl])
    rw [max_eq_right hm]
    exact os_average_high hg h

end HarmonicMap
