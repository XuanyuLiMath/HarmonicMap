module

public import HarmonicMap.SixSphere.SelfMNLow
public import HarmonicMap.SixSphere.SelfMNHigh
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Clearing the quadratic in g

III.7C.4 of `main.tex`. After subtraction of 0.0008Bg²,
linear interpolation recovers the entire polynomial.
-/

public section

namespace HarmonicMap

/-- The four endpoint tests imply the cleared inequality everywhere. -/
theorem self_mn_affine {y g L : ℝ} (hy' : y ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hl : 0 ≤ L) (hl' : L ≤ 1) :
    0 ≤ selfMNJ y g L := by
  have hw := sub_nonneg.mpr hl'
  have hw' : 1 - L ≤ 1 := by linarith only [hl]
  have h : 0 ≤ selfMNJ y 0 L ∧ 0 ≤ selfMNJ y (5 / 3) L := by
    rcases le_total y 0.725 with h₁ | h₁
    · simpa only [sub_sub_cancel] using self_mn_low h₁ hw
    · have h₂ : y - 0.725 ≤ 0.275 := by linarith only [hy']
      simpa only [show 0.725 + (y - 0.725) = y by ring, sub_sub_cancel] using
        self_mn_high (sub_nonneg.mpr h₁) h₂ hw hw'
  have he : selfMNJ y g L = (1 - 3 * g / 5) * selfMNJ y 0 L +
      (3 * g / 5) * selfMNJ y (5 / 3) L := by
    unfold selfMNJ selfMNF selfMNR
    ring
  rw [he]
  exact add_nonneg (mul_nonneg (by linarith only [hg']) h.1)
    (mul_nonneg (by linarith only [hg]) h.2)

end HarmonicMap
