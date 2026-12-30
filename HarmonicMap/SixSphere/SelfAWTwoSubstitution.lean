module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The two angular degree-two costs

III.4C.3, `main.tex` lines 14755–14806. Substitute the radius bound
into the two rows of (4C.7). The cubic margins have positive coefficients,
and the remaining slope errors are covered by x ≤ 1.
-/

public section

namespace HarmonicMap

/-- The even and odd coefficient estimates in (4C.7) after applying (AW2). -/
theorem self_aw_two_substitution {c d a e r x R l : ℝ}
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hx' : x ≤ 1) (hrr : r ≤ 1 - x / 2)
    (hR : 0 ≤ R) (hl : 0 ≤ l)
    (hc : c ^ 2 ≤ (190 - 170 * x + 70 * x ^ 2) * R)
    (hd : d ^ 2 ≤ (84 + 98 * x + 91 * x ^ 2) * R)
    (ha : a ^ 2 ≤ 826 * l * x) (he : e ^ 2 ≤ 855 * l * x) :
    (0.052 + 0.0635 * r) * c ^ 2 + 0.099 * r * d ^ 2 +
        (0.29255 + 0.026063 * r) * a ^ 2 + 0.15341 * r * e ^ 2 ≤
      (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * R + (395 - 76.5 * x) * l * x ∧
    (0.285 + 0.024 * r) * c ^ 2 + 0.123 * r * d ^ 2 +
        (0.17821 + 0.09634 * r) * a ^ 2 + 0.21970 * r * e ^ 2 ≤
      (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * R + (417 - 134.5 * x) * l * x := by
  have ht := hr.trans hrr
  have hc' := mul_le_mul hrr hc (sq_nonneg c) ht
  have hd' := mul_le_mul hrr hd (sq_nonneg d) ht
  have ha' := mul_le_mul hrr ha (sq_nonneg a) ht
  have he' := mul_le_mul hrr he (sq_nonneg e) ht
  have hlx := mul_nonneg hl hx
  have hs := mul_nonneg hlx (sub_nonneg.mpr hx')
  constructor <;>
    linarith only [hc, ha, hc', hd', ha', he', hlx, hs, hR, mul_nonneg hx hR,
      mul_nonneg (sq_nonneg x) hR, mul_nonneg (pow_nonneg hx 3) hR]

end HarmonicMap
