module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Scaling and sign accounting in the spherical comparison

III.3C.5, `main.tex` lines 12815–12891. The weak correction
appears exactly once after the two comparisons are added.
-/

public section

namespace HarmonicMap

private theorem re_eleven_sum {A E P Q B L F G H K J W m s v l : ℝ}
    (hv : 0 ≤ v) (hl : 0 ≤ l)
    (he : E + (P + Q) ≤ A)
    (ho : A + ((B + L - K + F + G + H) + (1 - m) * J + (W - l * (0.0957 + v))) ≤
      -0.02577 * s - 3.112 * s * v + (23 / 63 - 0.3838) * l) :
    let C := K - 0.02577 * s - 3.112 * s * v + (0.0606 + 1.034 * v) * l
    E + (1 - m) * J + (B + L + F + G + H) + W +
        (-C + P + Q) - 0.0165 * l ≤ 0 := by
  intro C
  unfold C
  linarith only [he, ho, hl, mul_nonneg hv hl]

private theorem re_eleven_scale {m γ a X Y R S J K W P l : ℝ}
    (hm : m < 1) (ha : 0 < a)
    (h : (1 - m) * X + 8.88 * (1 - m) * Y + (γ * (1 - m) * R + 1.644 * S) +
      (1 - m) * J + K + W + P - 0.0165 * l ≤ 0) :
    let t := a / (1 - m)
    a * X + 8.88 * a * Y + γ * a * R + 1.644 * t * S +
      a * J + t * K + t * W + t * P - 0.0165 * t * l ≤ 0 := by
  intro t
  have hd : 0 < 1 - m := sub_pos.mpr hm
  have ht : 0 < t := div_pos ha hd
  have he : t * (1 - m) = a := div_mul_cancel₀ a hd.ne'
  have hh := mul_nonpos_of_nonneg_of_nonpos ht.le h
  rw [← he]
  linarith only [hh]

/-- Add the even costs to the odd estimates, with the exact signed cubic term
and the two distinct target penalties. -/
theorem self_re_eleven_collect {A P Q B L F G H K J W m s v l γ a X Y R S : ℝ}
    (hv : 0 ≤ v) (hl : 0 ≤ l) (hm : m < 1) (ha : 0 < a)
    (he : (1 - m) * X + 8.88 * (1 - m) * Y + (γ * (1 - m) * R + 1.644 * S) + (P + Q) ≤ A)
    (ho : A + ((B + L - K + F + G + H) + (1 - m) * J + (W - l * (0.0957 + v))) ≤
      -0.02577 * s - 3.112 * s * v + (23 / 63 - 0.3838) * l) :
    let C := K - 0.02577 * s - 3.112 * s * v + (0.0606 + 1.034 * v) * l
    let t := a / (1 - m)
    a * X + 8.88 * a * Y + γ * a * R + 1.644 * t * S +
      a * J + t * (B + L + F + G + H) + t * W + t * (-C + P + Q) - 0.0165 * t * l ≤ 0 :=
  re_eleven_scale hm ha (re_eleven_sum hv hl he ho)

end HarmonicMap
