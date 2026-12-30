module

public import HarmonicMap.SixSphere.SelfHKCollect
import Mathlib.Tactic.Linarith

/-!
# The scalar terms left by the angular reduction

III.5H.2 of `main.tex`. Separate the terms used by (LP) and (FL1)
from the charges in (RE11).
-/

public section

namespace HarmonicMap

/-- Collect (4G.2) and (XO) with exactly the two spherical costs still to be added. -/
theorem self_hk_costs
    {H e₁ e₂ L V₀ R J₀ J₁ K W Z b v Rm : ℝ}
    {U A S C D T I F X Y N V g M P G E E' E'' J Δ B h₁ h₂ h₃
      c k m p q r s : ℝ}
    (hl : U + A + (S - C + D) ≤
      T + I + F - X - Y + N + V - g + M - P + (G + (E - E' - E'')) +
        J - Δ - B - h₁ - h₂ - h₃ - c - k * m + (p + q + r + s)) :
    U + A + (-H - e₁ - e₂ + S - C + D +
      (L + (J₀ - J₁) - K - (0.60 + 0.152 * Rm ^ 2) * b - W) + (v - R - Z) + V₀) ≤
    -H + T - g + M + I + F - P +
      (v - e₁ - e₂ + L + V₀ + (G + E - E' - E'') + J - 0.60 * b +
        (J₀ - R - K - Δ - 0.152 * Rm ^ 2 * b - W - B - h₁ - h₂ - h₃) -
        J₁ - Z - X - Y - c - k * m) +
      (p + q + r + s + N) + V := by
  linarith only [hl]

end HarmonicMap
