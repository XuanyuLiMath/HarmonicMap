module

public import HarmonicMap.Defs.SelfMLPoly
import Mathlib.Tactic.Ring

/-!
# The lower interval identity for (FI29)

III.7C.3 of `main.tex`. Use a common Bernstein basis
for all five polynomials. The seven coefficients include the
binomial factors.
-/

public section

namespace HarmonicMap

/-- The common coefficients after substituting the lower interval. -/
theorem self_ml_poly_lower (g T R ξ ν w : ℝ) :
    let v := 1 - w
    12800000000 * selfMLPoly g T R ξ ν (0.55 * w) =
      v ^ 6 * selfMLRow g T R ξ ν 12800000000 0 (-23040000000)
        512000000000 5956300800000 +
      w * v ^ 5 * selfMLRow g T R ξ ν 71520000000 21331200000 (-104096000000)
        (-3158400000000) 46899006720000 +
      w ^ 2 * v ^ 4 * selfMLRow g T R ξ ν 165600000000 99405680000 (-174880000000)
        (-8017880000000) 133492704000000 +
      w ^ 3 * v ^ 3 * selfMLRow g T R ξ ν 203200000000 186717168000 (-119360000000)
        1015796000000 186598396800000 +
      w ^ 4 * v ^ 2 * selfMLRow g T R ξ ν 139200000000 177003070200 (-4160000000)
        13287419400000 138484521600000 +
      w ^ 5 * v * selfMLRow g T R ξ ν 50400000000 84816524870 32480000000
        10319930800000 52387440000000 +
      w ^ 6 * selfMLRow g T R ξ ν 7520000000 16248870033 11104000000
        2395787400000 7951317120000 := by
  intro v
  unfold selfMLPoly selfMLRow selfLYTrace v
  ring

end HarmonicMap
