module

public import Mathlib.Basic.Real.Basic
import HarmonicMap.SixSphere.SelfWRFiveMixed
import Mathlib.Tactic.Linarith

/-!
# The scalar estimate for the even average

III.4B.1, `main.tex` (WR5)–(WR6), lines 14132–14219. The low
quadratic J covers both the cost L of the square completion and
the two mixed terms. These leave 18.57 − 2.17R on the squared
norm of the remainder.
-/

public section

namespace HarmonicMap

/-- Combine the low bound, the projected pairings and the cost bound in (WR5). -/
theorem self_wr_five_price (b v h₀ R X U V A B J P L : ℝ) :
    let Y := 10 * v
    0.405 * b ^ 2 + 39.8 * v ^ 2 + 1.385 * b ^ 2 - 0.578 * b * Y + 0.645 * Y ^ 2 ≤ J →
    0 ≤ h₀ → h₀ ≤ 0.021 →
    U ^ 2 ≤ 0.38 * b ^ 2 + 0.04 * Y ^ 2 →
    V ^ 2 ≤ 0.07 * b ^ 2 + 0.215 * Y ^ 2 →
    |A| ≤ U * X → |B| ≤ V * X →
    L ≤ 1.229 * b ^ 2 - 0.578 * b * Y + 0.504 * Y ^ 2 + 2 * B +
      (5.33 + 2.17 * R) * X ^ 2 + 14 * R * P →
    0.405 * b ^ 2 + 39.8 * v ^ 2 + (18.57 - 2.17 * R) * X ^ 2 - 14 * R * P ≤
      J + 28.9 * X ^ 2 + 2 * (1 - h₀) * A - L := by
  intro Y hJ hh hh' hU hV hA hB hL
  have hm := self_wr_five_mixed hh hh' hU hV hA hB
  linarith only [hJ, hm, hL]

end HarmonicMap
