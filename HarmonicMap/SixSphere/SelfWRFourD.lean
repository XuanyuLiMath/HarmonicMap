module

public import HarmonicMap.Defs.SelfWRSix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak rotation potential in the simultaneous bound

III.4B.5, `main.tex` lines 14398–14420. In coordinates (Y,b) the
coefficient of Y² in the difference is positive on the whole half-line.
The degree-four Bernstein coefficients certify the determinant on [0,1].
-/

public section

namespace HarmonicMap

/-- The quadratic upper bound for D in the pointwise estimate (W4b). -/
theorem self_wr_four_d (b Y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    selfWRSixD b Y x ≤ (2.7 - 1.6 * x + 3.1 * x ^ 2) * selfWRSixR b Y := by
  let a := 2064400 + 2900744 * x + 42949081 * x ^ 2
  let c := -31752240 + 109429684 * x - 193665514 * x ^ 2
  let d := 142261956 - 333977644 * x + 265021729 * x ^ 2
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 ≤ 4 * a * d - c ^ 2 := by
    have hy := sub_nonneg.mpr hx'
    refine le_of_le_of_eq (show (0 : ℝ) ≤
      166537582848000 * (1 - x) ^ 4 +
      6508233778462976 * x * (1 - x) ^ 3 +
      17005382264829952 * x ^ 2 * (1 - x) ^ 2 +
      3236634746782976 * x ^ 3 * (1 - x) +
      596376187008000 * x ^ 4 by positivity) ?_
    unfold a c d
    ring
  have h : 0 ≤ a * Y ^ 2 + c * Y * b + d * b ^ 2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * a by positivity)
    linarith only [sq_nonneg (2 * a * Y + c * b), mul_nonneg hd (sq_nonneg b)]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show (0 : ℝ) < 8639680 by norm_num)
  refine h.trans_eq ?_
  dsimp only [a, c, d, selfWRSixD, selfWRSixR]
  ring

end HarmonicMap
