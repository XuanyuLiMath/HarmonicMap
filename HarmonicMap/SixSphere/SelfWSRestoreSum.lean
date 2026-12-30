module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Accounting for the original weak correction

III.4G.4 of `main.tex`. The weak radial mean, the variance and (4C.4)
recover the two terms (W7) and (AE) after removing the strong bracket.
-/

public section

namespace HarmonicMap

/-- The residual terms of the weak comparison, with the original trace term explicit. -/
theorem self_ws_restore_sum {α D Lc I H S G J F W P Y Z Wc R L Hf A d m h b c k
    T St Rc B Q : ℝ}
    (hd : D = Lc + (-2) * α * I)
    (hr : (-2) * α * I + 2 * α * H + S + 2 * G - J = F - W + 2 * α * P)
    (hs : Y = 2 * α * P + 2 * α * Z - W - Wc)
    (ha : 2 * R - 2 * α * L = F + Hf)
    (hw : A = -75 * d * m * h + b - c - k + Y + 2 * R)
    (ht : T = St + Rc + B - Q - 2 * α * L) (T₀ : ℝ) :
    D + B + (-Q + 2 * α * H) + T₀ + S - 75 * d * m * h + b - c - k + 2 * G - J +
      2 * α * Z + Rc - Lc - Wc + Hf = T - St + A + T₀ := by
  linarith only [hd, hr, hs, ha, hw, ht]

end HarmonicMap
