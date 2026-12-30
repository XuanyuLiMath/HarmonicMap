module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The odd-degree contribution to (J7)

III.1.20, `main.tex` lines 8978–9026. The retained weight at each
degree at least five pays for the odd part of (LE) through (NE2).
Completing the square leaves costs in the spread and the mean mass.
-/

public section

namespace HarmonicMap

/-- The odd rotation cost, including zero odd mass and zero spread. -/
theorem self_g_twelve_odd_cost {v R e r : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.088)
    (hR : 0 ≤ R) (hR' : R ≤ 1) (he : 0 ≤ e) (hr : 0 ≤ r) :
    0.62 * Real.sqrt (54 * v * R) * Real.sqrt (14 / 1755 * r * (1 + 6 * e)) ≤
      0.400 * r + 0.104 * v + 0.055 * e := by
  have h : 0 ≤ v * r * (1 + 6 * e) := by positivity
  calc
    _ ≤ 0.400 * r + 0.104 * v * (1 + 6 * e) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith only [sq_nonneg (0.400 * r - 0.104 * v * (1 + 6 * e)),
        mul_le_mul_of_nonneg_right hR' h, h]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hv' he, he]

/-- At each odd degree at least five, the remainder from (TC1) covers
the directional part of the combined spectral estimate. -/
theorem self_g_twelve_odd_weight {j θ H : ℝ} (hj : 5 ≤ j) (hθ : 0 ≤ θ)
    (hH : 0.5166 ≤ H) :
    let r := j * (j + 5) - 24
    0.400 * r ≤ (H - 0.1) * r + 1.4 * (j - 3) + 0.2 * j * (2 * j + 3) * θ +
      13 / 44 * (0.44 * 0.84 - 1.70 * 0.60 * ((7 + 2 * j * θ) / (2 * j + 7))) * r := by
  intro r
  have hr : 0 ≤ r := by unfold r; linarith only [hj, sq_nonneg j]
  have hm : (7 + 2 * j * θ) / (2 * j + 7) ≤ 7 / 17 + θ := by
    rw [div_le_iff₀ (by linarith only [hj] : 0 < 2 * j + 7)]
    linarith only [hj, hθ]
  have ht : 13 / 44 * 1.70 * 0.60 * r ≤ 0.2 * j * (2 * j + 3) := by
    unfold r
    linarith only [hj, sq_nonneg (j - 5.3)]
  linarith only [mul_le_mul_of_nonneg_right hH hr, mul_le_mul_of_nonneg_right hm hr,
    mul_le_mul_of_nonneg_right ht hθ, hr, hj]

end HarmonicMap
