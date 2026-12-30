module

public import HarmonicMap.SixSphere.SelfMNAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weak correction for the symmetric potential

III.7C.4 of `main.tex`. Replace R by its upper
bound only for a nonnegative coefficient of R. The other case
uses the positive right side.
-/

public section

namespace HarmonicMap

/-- The right side of (FR5) is positive throughout the parameter range. -/
theorem self_mn_positive {y g : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) : 0 < selfMNF y g := by
  have h₁ := mul_le_mul_of_nonneg_left hg' hy
  have h₂ := mul_le_mul_of_nonneg_left hg' hg
  unfold selfMNF
  rcases le_total y 0.725 with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [hy', hg, h₁, h₂]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [hy', hg, h₁, h₂]

/-- The weak charge (FR5), with the full correction W(R+L) retained. -/
theorem self_mn_weak {y g L R β : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hl : 0 ≤ L) (hl' : L ≤ 1)
    (hr : 0 ≤ R) (hr' : R ≤ selfMNR y g L)
    (hb : β ≤ 5.4 * L * R / (4.52 - 2.23 * y)) :
    4 * β - (1.20 - 0.20 * g) * (R + L) ≤ selfMNF y g := by
  let B := 4.52 - 2.23 * y
  let W := 1.20 - 0.20 * g
  have hd : 0 < B := by unfold B; linarith only [hy']
  have hw : 0 ≤ W := by unfold W; linarith only [hg']
  have hc : (21.6 * L - B * W) * R ≤ B * (selfMNF y g + W * L) := by
    rcases le_total (21.6 * L) (B * W) with h | h
    · have hf := self_mn_positive hy hy' hg hg'
      exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hr).trans (by positivity)
    · have hj := self_mn_affine hy' hg hg' hl hl'
      change 0 ≤ B * (selfMNF y g + W * L) - (21.6 * L - B * W) * selfMNR y g L -
        0.0008 * B * g ^ 2 at hj
      linarith only [hj, mul_le_mul_of_nonneg_left hr' (sub_nonneg.mpr h),
        mul_nonneg hd.le (sq_nonneg g)]
  change 4 * β - W * (R + L) ≤ selfMNF y g
  apply le_of_mul_le_mul_right _ hd
  linarith only [hc, (le_div_iff₀ hd).mp hb]

end HarmonicMap
