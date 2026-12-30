module

public import HarmonicMap.SixSphere.SelfHDCoeffs
import Mathlib.Tactic.Linarith

/-!
# The odd terms with their original signs

III.5H.1 of `main.tex`. Pay the three signed pairs using the absolute
bounds from (OC). The only discarded term is the nonnegative shifted cubic.
-/

public section

namespace HarmonicMap

/-- Collect the odd low form including the (HT3) part of the angular cubic. -/
theorem self_hj_odd_merge
    {I J U W Q A C K N Y V H E B D F Z G P S X M T R L m v p x : ℝ}
    (h : |I| + |J| + U + 5 * W + Q + A + C + |K| + 10.81 * N + 15 * Y ≤
      V + H + E + B + D + F + Z + G + (P + S + X + M + T + (R + L)))
    (hQ : 0 ≤ Q) (hm : R ≤ m) (hv : v = V) (hp : p = P + S) (hx : x = X)
    {O : ℝ} (ho : O = m + v + p + x + (I + J + K)) :
    U + 5 * W + A + C + 10.81 * N + 15 * Y ≤
      O + T + H + E + B + D + F + Z + G + M + L := by
  linarith only [h, hQ, hm, hv, hp, hx, ho, neg_le_abs I, neg_le_abs J, neg_le_abs K]

end HarmonicMap
