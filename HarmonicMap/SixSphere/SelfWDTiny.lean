module

public import HarmonicMap.Defs.SelfWD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-nine certificates for (WJ3) on the radius interval [0, 0.1]

III.4E.3 of `main.tex`. The integer coefficients include the
binomial factors and the inverse ninth power of the interval
length, after clearing a common positive denominator.
-/

public section

namespace HarmonicMap

/-- The cleared small-radius test, including the constant term at the pole. -/
theorem self_wd_tiny_even (r : ℝ) (hl : 0 ≤ r) (hr : r ≤ 0.1) :
    0 < selfWDCleared false r -
      r ^ 2 * (selfWDA false r + 0.10 * selfWDL false r + selfWDK false r + 8 + 800) := by
  let u := r - 0
  let v := 0.1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 <
      37360000000 * v ^ 9 +
      336240000000 * u * v ^ 8 +
      1312786600000 * u ^ 2 * v ^ 7 +
      2912604800000 * u ^ 3 * v ^ 6 +
      4029216874000 * u ^ 4 * v ^ 5 +
      3575104198000 * u ^ 5 * v ^ 4 +
      2004013006000 * u ^ 6 * v ^ 3 +
      663269173660 * u ^ 7 * v ^ 2 +
      108634351463 * u ^ 8 * v +
      4792659777 * u ^ 9 := by
    rcases hu.eq_or_lt with h | h
    · have : 0 < v := by unfold u at h; unfold v; linarith
      positivity
    · positivity
  apply pos_of_mul_pos_left _
    (by norm_num : (0 : ℝ) ≤ 4)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

/-- The cleared small-radius test, including the constant term at the pole. -/
theorem self_wd_tiny_odd (r : ℝ) (hl : 0 ≤ r) (hr : r ≤ 0.1) :
    0 < selfWDCleared true r -
      r ^ 2 * (selfWDA true r + 0.10 * selfWDL true r + selfWDK true r + 8 + 800) := by
  let u := r - 0
  let v := 0.1 - r
  have hu : 0 ≤ u := sub_nonneg.mpr hl
  have hv : 0 ≤ v := sub_nonneg.mpr hr
  have he : 0 <
      37360000000 * v ^ 9 +
      336240000000 * u * v ^ 8 +
      1314226600000 * u ^ 2 * v ^ 7 +
      2922545200000 * u ^ 3 * v ^ 6 +
      4058619274000 * u ^ 4 * v ^ 5 +
      3623409682000 * u ^ 5 * v ^ 4 +
      2051618942000 * u ^ 6 * v ^ 3 +
      691412074980 * u ^ 7 * v ^ 2 +
      117874682103 * u ^ 8 * v +
      6092541099 * u ^ 9 := by
    rcases hu.eq_or_lt with h | h
    · have : 0 < v := by unfold u at h; unfold v; linarith
      positivity
    · positivity
  apply pos_of_mul_pos_left _
    (by norm_num : (0 : ℝ) ≤ 4)
  refine he.trans_eq ?_
  simp [selfWDA, selfWDK, selfWDCleared, selfWDL, u, v]
  ring

end HarmonicMap
