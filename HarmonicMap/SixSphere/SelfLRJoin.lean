module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Summing the two inverse costs

III.6B.3 of `main.tex`. The variable source keeps the full
common coefficient L. The difference between the reciprocals
of the two floors occurs only on its constant mode.
-/

public section

namespace HarmonicMap

/-- Reassemble the signed lower bound using the three orthogonal radial pieces. -/
theorem self_lr_join {F X Y Z U V P Q H J D B L v₀ v₂ v₄ vR M : ℝ}
    (hx : X = Y + D * (Z + H)) (hu : U = P + Q + J)
    {W S T A C N G I K : ℝ} (hv : V = W + S + T) (hg : G = I + K)
    (hm : M = v₀ + v₂ + v₄ + vR)
    (h₀ : -A / 4 + I - (B⁻¹ * v₀ + L⁻¹ * v₂) / 4 ≤ Y + P + W)
    (h₂ : -C / 4 + K - L⁻¹ * v₄ / 4 ≤ D * Z + Q + S)
    (ht : -N / 4 - L⁻¹ * vR / 4 ≤ D * H + J + T)
    (hf : F = A + C + N) :
    -F / 4 + G - (L⁻¹ * M + (B⁻¹ - L⁻¹) * v₀) / 4 ≤ X + U + V := by
  rw [hx, hu, hv, hg, hm, hf]
  linarith only [h₀, h₂, ht]

end HarmonicMap
