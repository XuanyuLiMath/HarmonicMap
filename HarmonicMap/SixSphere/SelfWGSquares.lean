module

public import HarmonicMap.Defs.SelfWG
public import HarmonicMap.Defs.SelfWHTen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two squares leading to (WH16)

III.4G.2 of `main.tex`. Multiply the estimate by the positive
row parameter L. This avoids dividing by the two moment budgets,
either of which may vanish.
-/

public section

namespace HarmonicMap

/-- The spread term with the denominator absorbed into the row estimate. -/
theorem self_wg_spread (r p L : ℝ) :
    L * (8.62 * r * p) ≤ 0.414 * L ^ 2 * p ^ 2 + 44.88 * r ^ 2 := by
  linarith only [sq_nonneg (0.414 * L * p - 4.31 * r), sq_nonneg r]

private theorem wg_cross_sq {X Y Z : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (h : Z ^ 2 ≤ 4 * X * Y) : Z ≤ X + Y := by
  by_cases hz : 0 ≤ Z
  · apply (sq_le_sq₀ hz (add_nonneg hx hy)).mp
    linarith only [h, sq_nonneg (X - Y)]
  exact (le_of_not_ge hz).trans (add_nonneg hx hy)

/-- The off-diagonal contribution, after clearing the denominator in (WH16). -/
theorem self_wg_cross (x R l τ L D B : ℝ) (hx : 0 ≤ x) (hR : 0 ≤ R) (hl : 0 ≤ l)
    (hL : 0 < L) (hd : 0 < L - D)
    (h : L * τ ^ 2 * x * (46 - 16 * x) ^ 2 ≤ 4 * (L - D) * B) :
    L * (τ * selfWHTenK x R l) ≤ L * (L - D) * R + B * l := by
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_right
    ((show 0 ≤ L * τ ^ 2 * x * (46 - 16 * x) ^ 2 by positivity).trans h)
    (by positivity : 0 < 4 * (L - D))
  apply wg_cross_sq (by positivity) (by positivity)
  unfold selfWHTenK
  rw [mul_pow, mul_pow, mul_pow (46 - 16 * x), Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ L * R * l by positivity)]

/-- An upper bound for the degree-one diagonal without the constant cutoff. -/
theorem self_wg_diagonal (odd : Bool) (x R l : ℝ) (hR : 0 ≤ R) :
    selfWHTenD odd x R l ≤ selfWGD odd x * R + selfWGG odd x * l := by
  have h := mul_le_mul_of_nonneg_right (min_le_right (4.25 : ℝ) (2.70 + 1.6 * x ^ 2)) hR
  unfold selfWHTenD selfWGD selfWGG
  dsimp only
  linarith only [h]

/-- The first three terms of (WH13) fit below H minus the strong budget charge. -/
theorem self_wg_height (odd : Bool) (x R l r p P τ L H : ℝ)
    (hx : 0 ≤ x) (hR : 0 ≤ R) (hl : 0 ≤ l) (hl' : l ≤ 0.1) (hr : r ^ 2 = 1 - x)
    (hL : 0 < L) (hb : R + 1.63 * l ≤ 1 - P - 0.414 * p ^ 2)
    (h : selfWGHeight odd x τ L H) :
    8.62 * r * p + selfWHTenD odd x R l + τ * selfWHTenK x R l ≤ H - L * P := by
  obtain ⟨hd, hf, hq⟩ := h
  have hk := self_wg_cross x R l τ L _ _ hx hR hl hL hd hq
  have hs := self_wg_spread r p L
  rw [hr] at hs
  apply le_of_mul_le_mul_left _ hL
  linarith only [hs, hk, mul_le_mul_of_nonneg_left (self_wg_diagonal odd x R l hR) hL.le,
    mul_le_mul_of_nonneg_left hb (sq_nonneg L), mul_nonneg hf (sub_nonneg.mpr hl')]

end HarmonicMap
