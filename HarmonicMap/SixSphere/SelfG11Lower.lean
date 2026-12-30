module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The lower polynomial for (G11)

In `main.tex` III.1.17, lines 8616–8650, use the sharper pair estimate
for the contribution from all seven axes. The coefficient 0.62 in
the remaining six-axis term of (J4) suffices for this bound.
-/

public section

namespace HarmonicMap

/-- The positive terms in the first spread comparison dominate the polynomial in `τ L`. -/
theorem self_g_eleven_lower {τ L B d R v y T l : ℝ} (hτ : 0 ≤ τ) (ht : τ ≤ 0.0641)
    (htv : τ ^ 2 * v = 0.019 ^ 2) (htv' : 0.005636 ≤ τ * v)
    (hv : 0.088 ≤ v) (hy : 1.14 ≤ y) (hL : 0 ≤ L) (hB : L ^ 2 / 5 ≤ B)
    (hR : 6 / 7 * v * 0.684 + 0.31 * l ≤ d * R) (hT : T ≤ 0.0042)
    (hl : l ≤ 0.16) (hd : v = d - (1 - l) ^ 2 / 6) :
    0.0621 + 0.96 * (τ * L) ^ 2 + 0.0431 * (τ * L) ≤
      0.168 * d - 0.0143 + 0.055 * (d * R) + ((8.30 * τ - 11.42 * τ ^ 2 + 0.015 * 0.62) * v
        - 1.69 * T + 0.308 * τ * (B + (y - 1) * L)) := by
  have hb : 0.96 * (τ * L) ^ 2 ≤ 0.308 * τ * B := by
    have hp := mul_nonneg hτ (sq_nonneg L)
    linarith only [hp, mul_le_mul_of_nonneg_right ht hp, mul_le_mul_of_nonneg_left hB hτ]
  have hc := mul_nonneg hτ hL
  have hbase : 0.168 * (v + 0.1176) + 0.055 * 0.31 * 0.16 ≤
      0.168 * d + 0.055 * 0.31 * l := by
    linarith only [hd, hl, sq_nonneg (l - 0.16)]
  linarith only [hbase, htv, htv', hv, hR, hT, hb, hc, mul_le_mul_of_nonneg_right hy hc]

end HarmonicMap
