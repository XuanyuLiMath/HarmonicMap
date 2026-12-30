module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Accounting for the contracted quadratic and fourth projections

III.3E.6, `main.tex` lines 13443–13563, (M.10). The scale
factor multiplies the even inputs only. Thus the mean term
is scaled twice, and the cubic remainder is left unchanged.
-/

public section

namespace HarmonicMap

/-- Collect the signed pieces and charge the three linear terms exactly once. -/
theorem self_moment_ten_collect {β m X₀ X q w n P S R H F₂ F₄ : ℝ}
    {A Z₁ Z₃ Q₁ Q₃ ZW NC Y₁ Y₃ Y₄ : ℝ}
    (hβ : 0 ≤ β) (hX : X = β * X₀)
    (hS : S = P + (23.4 - 51.1 * m) * q ^ 2 - 5.9 * m * X₀ * q - 2 * R)
    (h₇ : -(β * (A + Z₁ + Z₃)) = H)
    (hs : β * (Y₁ + Y₃ + Y₄) ≤
      β * (Z₁ + Z₃) + β * (Q₁ + Q₃) + |β * ZW| + β * |NC| +
        6.62 * (β * q) * w + 8.21 * w * (β * n))
    (hq : 5.9 * m * X * q + (Q₁ + Q₃) + 2 * β * R ≤ F₂ * q)
    (hw : |β * ZW| ≤ 0.367 * w) (hn : |NC| ≤ F₄ * n) :
    β ^ 2 * P + H +
      ((23.4 - 51.1 * m) * (β * q) ^ 2 + 10 * w ^ 2 + (16.1 + 6 * m) * (β * n) ^ 2 -
        6.62 * (β * q) * w - 8.21 * w * (β * n) -
        F₂ * (β * q) - 0.367 * w - F₄ * (β * n)) ≤
      β ^ 2 * S + 10 * w ^ 2 + (16.1 + 6 * m) * (β ^ 2 * n ^ 2) -
        β * (A + Y₁ + Y₃ + Y₄) := by
  rw [hX] at hq
  rw [hS, ← h₇]
  linarith only [hs, hw, mul_le_mul_of_nonneg_left hn hβ, mul_le_mul_of_nonneg_left hq hβ]

end HarmonicMap
