module

public import HarmonicMap.SixSphere.SelfHJPair
public import HarmonicMap.SixSphere.SelfHJEven
public import HarmonicMap.SixSphere.SelfHJShift
public import HarmonicMap.Defs.SelfHK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Collecting the signed and quadratic terms

III.5H.1 of `main.tex`. Cancel the mixed quadratic charges and the two
symmetric and skew costs. The odd and even radial masses add back to the
unreflected first angular mass.
-/

public section

namespace HarmonicMap

/-- The two conventions for the coefficient of the symmetric cost agree. -/
theorem self_hk_symmetric (a b Y : ℝ) :
    (5 + 4 * a ^ 2 / b) * Y = (5 + 4 * (a ^ 2 / b)) * Y := by
  ring

/-- Combine the two parities before making the shift of the mean. -/
theorem self_hk_parities
    {C L A N O R H E d x B M J Z δ b Y G P F X₁ X₂ X₃
      S U I V K W Q D₀ D₁ T H₀ M₀ A₂ g a m : ℝ}
    (hp : C + L + A - 0.42 * N + O ≤
      R + H + E + (8.88 * (d + x) - B) * M + J + Z +
        (5 + 4 * δ ^ 2 / b) * Y + 2.92 * G + P + F - X₁ - X₂ - X₃)
    (he : S + U - I + V + 0.42 * N + K ≤
      C + L + A - W - Q - D₀ - D₁ - T + H₀ -
        (5 + 4 * (δ ^ 2 / b)) * Y - 2.92 * G - B * M₀ + A₂)
    (ha : a = g + d + x) (hm : m = M + M₀) :
    (U - I + V + D₀ + D₁) + (S - Z) + W + (Q + K) + O ≤
      R - T + (H₀ + H) + J - B * m + (E + 8.88 * (a - g) * M) +
      A₂ + (P + F) - X₁ - X₂ - X₃ := by
  rw [self_hk_symmetric δ b Y] at hp
  rw [ha, hm]
  linarith only [hp, he]

/-- Apply the mean estimate and restore the two costs in (WH9). -/
theorem self_hk_collect
    {U S Z W Q K O R T H J B m E X₂ P Y₁ Y₂ Y₃
      A A₁ A₂ A₃ A₄ F L M D Δ V C c : ℝ}
    (h : U + (S - Z) + W + (Q + K) + O ≤
      R - T + H + J - B * m + E + X₂ + P - Y₁ - Y₂ - Y₃)
    (hs : A + A₁ + A₂ - A₃ - A₄ + F ≤
      W + L + (M + (Q + K)) - D - (Δ + V) - C)
    (hc : c = C + O) :
    U + (A + F) + (S - Z + (A₁ + A₂ - A₃ - A₄)) ≤
      R - D + M - T + H + J - Δ - V - Y₁ - Y₂ - Y₃ - c - B * m +
      (L + E + X₂ + P) := by
  linarith only [h, hs, hc]

end HarmonicMap
