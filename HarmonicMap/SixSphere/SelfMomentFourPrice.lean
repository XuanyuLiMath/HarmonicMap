module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Coefficients retained after centering

III.3E.3, `main.tex` lines 13247–13258. Collect the three pieces
of the cubic residual, the weak cubic and the costs at degree five
and above.
-/

public section

namespace HarmonicMap

/-- The coefficients 10, 6(1−m), 18.8 and .60 in the centered comparison. -/
theorem self_moment_four_price {m D A B C E F G N p q Z X Y U V W : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 0.232) (hD : 10 ≤ D)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hf : 0 ≤ F) (hg : 0 ≤ G) (hn : 0 ≤ N) (hp : 0 ≤ p) (hz : 0 ≤ Z)
    (hy : 0.60 * Y ≤ (1 - m) * V) (hu : 0.60 * U ≤ 0.671 * W) :
    10 * (A + B + C) + 6 * (1 - m) * (p + q) + 18.8 * (E + F + G) +
      0.60 * (X + Y + U) ≤
      11.68 * A + D * B + 18.8 * (E - N) + 30 * N + 0.60 * X +
      (1 - m) * (13.5 * C + 51 * F + V) +
      (12 * p + 6 * (1 - m) * q + 6 * m * Z + 0.671 * (34 * G + W)) := by
  linarith only [ha, hc, hf, hg, hn, hp, hy, hu, mul_nonneg hm hp, mul_nonneg hm hz,
    mul_le_mul_of_nonneg_right hD hb, mul_le_mul_of_nonneg_right hm' hc,
    mul_le_mul_of_nonneg_right hm' hf]

end HarmonicMap
