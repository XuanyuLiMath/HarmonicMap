module

public import HarmonicMap.Defs.SelfMLPoly
import Mathlib.Tactic.Ring

/-!
# The upper interval identity for (FI29)

III.7C.3 of `main.tex`. Use a common Bernstein basis
for all five polynomials. The seven coefficients include the
binomial factors.
-/

public section

namespace HarmonicMap

/-- The common coefficients after substituting the upper interval. -/
theorem self_ml_poly_upper (g T R ξ ν w : ℝ) :
    let v := 1 - w
    12800000000 * selfMLPoly g T R ξ ν (0.55 + 0.45 * w) =
      v ^ 6 * selfMLRow g T R ξ ν 7520000000 16248870033 11104000000
        2395787400000 7951317120000 +
      w * v ^ 5 * selfMLRow g T R ξ ν 40800000000 107865061830 94560000000
        17692282800000 43879190400000 +
      w ^ 2 * v ^ 4 * selfMLRow g T R ξ ν 91200000000 293352037200 306240000000
        50934443400000 97326057600000 +
      w ^ 3 * v ^ 3 * selfMLRow g T R ξ ν 107200000000 418698264000 501440000000
        73005588000000 110903356800000 +
      w ^ 4 * v ^ 2 * selfMLRow g T R ξ ν 69600000000 329484240000 445920000000
        55022040000000 68275872000000 +
      w ^ 5 * v * selfMLRow g T R ξ ν 23520000000 133992000000 206304000000
        20678400000000 21457854720000 +
      w ^ 6 * selfMLRow g T R ξ ν 3200000000 21408000000 39040000000
        3024000000000 2687155200000 := by
  intro v
  unfold selfMLPoly selfMLRow selfLYTrace v
  ring

end HarmonicMap
