module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Linarith

/-!
# Collecting the ordinary angular terms

III.5B of `main.tex`. Combine the tangential, rotation and
quadratic estimates while retaining the two low signed couplings.
-/

public section

namespace HarmonicMap

/-- Collect the low potential terms in (W7) after paying the high charges. -/
theorem self_hd_collect {p r k A D V l : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ V)
    {m₀ m₁ m₂ m₃ m₄ m₅ m m' c₁ c₂ c₃ c c' e e' : ℝ}
    (hm : m' = m₀ + m₁ + m₂ + m₃ + m)
    (hc : c' = c₁ + c₂ + c₃ + c) (he : e' = 5 * m₁ + 12 * m₂ + 21 * m₃ + e)
    {n₁ a₁ n₂ a₂ s₂ b₂ a₃ b₃ b₄ j₀ j₁ w₀ w₁ w₂ w h u : ℝ}
    (ht : 5 / 6 * m₀ + (n₁ + 3 / 4 * a₁) + (b₂ / 6 + n₂ + s₂) + b₃ / 4 -
      Real.sqrt 5 / 3 * j₀ - Real.sqrt 3 / 2 * j₁ ≤ m' - h)
    (hw : w₁ + 2 * w₂ + 2 * w₀ ≤
      w + 11.5 * p * m₂ + 12.75 * p * m₃ + 100 * m₄ + 160 * m₅ + Real.sqrt 20 * k * m)
    (hu : u ≤ A * (16 * m₃) + l * (c₃ - 5 * m₃) - D * m₃ + V / 4 * b₃ -
      12.75 * p * r * m₃ - 11 * b₃ - 5.6 * a₃ - 2 * m₃ - 2.13 * m₃) :
    let P₀ := ((-5) * A - D - 5 * l + 5 / 6 * V) * m₀
    let P₁ := l * (c₁ - 5 * m₁) - D * m₁ + V * (n₁ + 3 / 4 * a₁)
    let P₂ := A * (7 * m₂) + l * (c₂ - 5 * m₂) - D * m₂ + V * (b₂ / 6 + n₂ + s₂) +
      12 * l * b₄ - 11.5 * p * r * m₂ - 2 * m₂ - 4.42 * r * a₂
    let I₀ := 2 * r * w₀ - Real.sqrt 5 / 3 * V * j₀
    let I₁ := 2 * r * w₂ - Real.sqrt 3 / 2 * V * j₁
    let T := 12 * l * b₄ + 100 * r * m₄ + 160 * r * m₅
    let B := A * (e - 5 * m) + l * (c - 5 * m) - (D + Real.sqrt 20 * k * r + 17.43) * m
    let G := 4.42 * r * a₂ + 5.6 * a₃ + 2 * m₂ + 2 * m₃ + 15.3 * m
    let F := A * (e' - 5 * m') + l * (c' - 5 * m') - D * m' + V * (m' - h)
    P₀ + (P₁ + r * w₁) + P₂ + I₀ + I₁ + (u + B - T) + G + 11 * b₃ + 2.13 * (m₃ + m) ≤
      F + r * w := by
  dsimp only
  rw [hm] at ht
  rw [hm, hc, he]
  linarith only [mul_le_mul_of_nonneg_left ht hv, mul_le_mul_of_nonneg_left hw hr, hu]

end HarmonicMap
