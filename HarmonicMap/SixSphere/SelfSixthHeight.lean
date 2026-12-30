module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Height after (G3)

III.1.9, `main.tex` lines 6795–6798 and 6850–6857. Bound the part of
(23) independent of the spread before rescaling by the row parameter.
-/

public section

namespace HarmonicMap

/-- The uniform height used in the sixth and seventh comparisons. -/
theorem self_sixth_height {z : ℝ} (hz : z ≤ 0.665) :
    let u := max 0.60 z
    0.3818 + 0.00558 * u + 0.02509 * max (u / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * u) * min (u / (1 - 8 * u / 27)) 3.858 ≤ 0.45175 := by
  intro u
  have hu : u ≤ 0.665 := max_le (by norm_num) hz
  have hu0 : 0 ≤ u := le_trans (by norm_num) (le_max_left _ _)
  have hm : u / 1.8 - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (by norm_num : (0 : ℝ) < 1.8)]
    linarith only [hu]
  have h₁ : 0.06667 / (1 - 0.241 * u) ≤ 0.06667 / (1 - 0.241 * 0.665) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hu])
  have h₂ : u / (1 - 8 * u / 27) ≤ 0.665 / (1 - 8 * 0.665 / 27) := by
    rw [div_le_div_iff₀ (by linarith only [hu]) (by norm_num)]
    linarith only [hu]
  have hm0 : 0 ≤ min (u / (1 - 8 * u / 27)) 3.858 :=
    le_min (div_nonneg hu0 (by linarith only [hu])) (by norm_num)
  have h := mul_le_mul h₁ ((min_le_left _ _).trans h₂) hm0 (by norm_num)
  rw [max_eq_right hm]
  norm_num at h
  linarith only [hu, h]

end HarmonicMap
