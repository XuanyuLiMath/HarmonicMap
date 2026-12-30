module

public import HarmonicMap.SixSphere.SelfMomentThirteen
import Mathlib.Tactic.Linarith

/-!
# The leading moment bound after the cubic losses

III.3E.7, `main.tex` (M.13). Expanding the final square in (M.8) and
bounding the quartic spread term gives the positive form of (M.13).
-/

public section

namespace HarmonicMap

/-- The lower bound (M.8) covers the loss (M.12), the weak cost and the deficit in (M.5). -/
theorem self_moment_thirteen_leading {m l X V : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hn : 12 * X ^ 2 + 168 * V ^ 2 = 1) :
    0.1291 + 0.0551 * l - (2.33 - 11.43 * m ^ 2 - 1.01 * l) * m ^ 2 + 0.023 * l <
      (1.896 - 0.894 * m - 0.275 * m ^ 2 + 2.45 * l) * X ^ 2 +
        (29.82 - 20.8 * m) * V ^ 2 - (0.27 + 2.70 * m + 6.27 * m ^ 2) * X * V +
        (32.5 * m ^ 2 + 6.72 * l) * (V - 0.2 * X) ^ 2 -
        (0.008 + 0.112 * m + m ^ 2) := by
  have h := self_moment_thirteen hm hl hl' hn
  dsimp only at h
  have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hm' 2) (sq_nonneg m)
  linarith only [h, h₄]

end HarmonicMap
