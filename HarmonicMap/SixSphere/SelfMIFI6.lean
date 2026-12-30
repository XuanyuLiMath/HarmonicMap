module

public import HarmonicMap.Defs.SelfMI
public import HarmonicMap.SixSphere.SelfMILeft
public import HarmonicMap.SixSphere.SelfMIRight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The symmetric potential in (FI6)

III.7C.1 of `main.tex`. The two intervals overlap.
Keep the smaller of all three bounds at each height.
-/

public section

namespace HarmonicMap

/-- The uniform bound for the trace-free symmetric row in (FI6). -/
theorem self_mi_fi6 {p r ν ξ ζ : ℝ} (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hν : 0 ≤ ν) (hξ : 0 ≤ ξ) (hζ : ξ ≤ ζ)
    (β u g Y Z : ℝ) :
    4 - 4 * β - u - g * (17 * Y + 24 * Z) + selfMIMin p ν ξ ζ ≤
      selfMISym p β u g ν ξ ζ Y Z r := by
  let q := max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2)
  have hq : 0 ≤ q := le_max_of_le_left (by positivity)
  unfold selfMISym selfETSym selfMIMin
  by_cases hx : 1 - r ^ 2 ≤ 0.58
  · have hl := self_mi_left hr hr' hx hq hν hξ hζ
    unfold q at hl
    refine (add_le_add le_rfl (min_le_left _ _)).trans ?_
    linarith only [hl]
  · have hb : r ≤ 0.65 := by
      by_contra! hn
      linarith only [hx, mul_self_le_mul_self (by norm_num) hn.le]
    have hu := self_mi_right (q := q) hr hb hν hξ hζ
    unfold q at hu
    refine (add_le_add le_rfl (min_le_right _ _)).trans ?_
    linarith only [hu]

end HarmonicMap
