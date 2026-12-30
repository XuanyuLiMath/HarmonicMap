module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Linarith

/-!
# The remaining degree-one contributions

III.4F.4 of `main.tex`. Use the quadratic and cubic masses
already present in (RE11). The odd high mass cancels exactly.
-/

public section

namespace HarmonicMap

/-- Combine (WH4), (WH7) and (WH8) with the angular-one part of (RE11).
Here H is the integral of the even potential and X, Y are the parity masses. -/
theorem self_wh_balance {X Y U V H J I K P Q : ℝ} (a t s : ℝ)
    (hu : U ≤ X) (hj : H + (60 * Y + 10 * (Y - V)) ≤ J)
    (hi : |I| ≤ U + 32.35 * s * (X - U) + P)
    (hk : |K| ≤ (15 + 8 * s) * V + (25 + 13.25 * s) * (Y - V) + Q) :
    let E := 22.875 - 28.65 + 3.65 * s + 5.23 * s + 8.88 * (a - s)
    let O := 40.225 + 6 * s + 12 * t - 14 * s
    let A := 8.88 * a * X + 32.35 * s * (X - U)
    let B := 12 * t * Y + 5.25 * s * (Y - V)
    |I| + |K| + (2.625 + 2.15) * (X + Y) + (H + E * X + O * Y) ≤
      J + A + B + P + Q := by
  dsimp only
  linarith only [hu, hj, hi, hk]

end HarmonicMap
