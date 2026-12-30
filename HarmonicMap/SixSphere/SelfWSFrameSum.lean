module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Cancellation in the strong comparison

III.4G.4 of `main.tex`. Use the spread identity and the adjacent term
once each, with the original bracket from (W7).
-/

public section

namespace HarmonicMap

/-- Compare the retained strong terms with the weak part of the spherical penalty. -/
theorem self_ws_frame_sum {R D C C' H Y X W T St A B L₂ L₂' K K' h J L₁ : ℝ}
    (hm : R ≤ D + (C + C') + H + Y + X + W)
    (hr : D + H = T - St + A + B)
    (ha : L₂ = L₂' + Y)
    (hk : K = 0) (hk' : K' + C + C' = 0)
    (hi : -h + T + A + X - J + L₁ + L₂ + K ≤ 0) :
    -h + St - J + L₁ + L₂' + K' - B + R ≤ W := by
  linarith only [hm, hr, ha, hk, hk', hi]

end HarmonicMap
