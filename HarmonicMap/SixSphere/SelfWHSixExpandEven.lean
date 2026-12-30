module

public import HarmonicMap.Defs.SelfAW
public import HarmonicMap.Defs.SelfWHSix
import Mathlib.Tactic.Ring

/-!
# Even source coefficients in angular degree one

III.4F.2 of `main.tex`, (WH6). Subtracting the two rotation
coefficients in (4C.4) cancels their common term. Collecting the
quadratic moment and shifted mean gives the two scalar sources.
-/

public section

namespace HarmonicMap

/-- The two coefficients of the even source after removing the common factor αz. -/
theorem self_wh_six_expand_even (r b v : ℝ) :
    let x := 1 - r ^ 2
    let L := 5 - 2.25 * 0.68 / (1 + 0.10 / 4)
    let P := v + (2.625 * x - 0.575) * b
    let j := 0.74 * b - 4.25 * v
    let J := selfWJCoeffB r * b + selfWJCoeffV r * v
    J + 2 * r * (selfAWU 6 x - selfAWU 0 x) * P + (62.5 - (7 + 14 * L) * r) * j =
      selfWHSixEB r * b + selfWHSixEV r * v := by
  dsimp only [selfAWU, selfWHSixEB, selfWHSixEV]
  ring

end HarmonicMap
