module

public import HarmonicMap.Defs.SelfFE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Interpolation of the even average estimate

III.5C.2 of `main.tex`. The form is affine in the derivative
coefficient. Each chord of the tabulated polygon therefore gives
an inequality on the entire interval between its endpoints.
-/

public section

namespace HarmonicMap

/-- Interpolate the nine lower bounds of (FE2), then use the nonnegative slope. -/
theorem self_fe_interpolate {c m k d : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (h₀ : 0.01 ≤ d)
    (h1 : -1.54 * k ≤ c + 0.01 * m)
    (h2 : -0.89 * k ≤ c + 0.02 * m)
    (h3 : -0.37 * k ≤ c + 0.04 * m)
    (h4 : 0.2 * k ≤ c + 0.075 * m)
    (h5 : 0.54 * k ≤ c + 0.125 * m)
    (h6 : 0.79 * k ≤ c + 0.2 * m)
    (h7 : 1.03 * k ≤ c + 0.35 * m)
    (h8 : 1.21 * k ≤ c + 0.6 * m)
    (h9 : 1.35 * k ≤ c + 1 * m) :
    selfFEValue d * k ≤ c + d * m := by
  have hi := le_refl (selfFEValue d)
  unfold selfFEValue at hi
  simp only [le_min_iff] at hi
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := hi
  rcases le_total d 0.02 with hu | h₁
  · refine (mul_le_mul_of_nonneg_right u1 hk).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h₀)]
  rcases le_total d 0.04 with hu | h₂
  · refine (mul_le_mul_of_nonneg_right u2 hk).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr h₁)]
  rcases le_total d 0.075 with hu | h₃
  · refine (mul_le_mul_of_nonneg_right u3 hk).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr h₂)]
  rcases le_total d 0.125 with hu | h₄
  · refine (mul_le_mul_of_nonneg_right u4 hk).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h4 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr h₃)]
  rcases le_total d 0.2 with hu | h₅
  · refine (mul_le_mul_of_nonneg_right u5 hk).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr h₄)]
  rcases le_total d 0.35 with hu | h₆
  · refine (mul_le_mul_of_nonneg_right u6 hk).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h7 (sub_nonneg.mpr h₅)]
  rcases le_total d 0.6 with hu | h₇
  · refine (mul_le_mul_of_nonneg_right u7 hk).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h7 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h8 (sub_nonneg.mpr h₆)]
  rcases le_total d 1 with hu | h₈
  · refine (mul_le_mul_of_nonneg_right u8 hk).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h8 (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left h9 (sub_nonneg.mpr h₇)]
  refine (mul_le_mul_of_nonneg_right u9 hk).trans ?_
  linarith only [h9, mul_le_mul_of_nonneg_right h₈ hm]

end HarmonicMap
