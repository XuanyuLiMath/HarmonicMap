module

public import HarmonicMap.Defs.SelfHB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The four potentials of angular degree two

III.5D.1 of `main.tex`. Use the coefficient of (W7) before rounding.
The odd potentials retain the gain from the radial derivative.
The tangential gain is common to both parities.
-/

public section

namespace HarmonicMap

/-- The four rows of (HB), after the listed deductions. -/
theorem self_hb_input {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p : ℝ) :
    let s := r ^ 2
    let x := 1 - s
    let κ := 1 + 0.10 * x
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * x)
    let lam := 5.1 * κ ^ 2 - 4.5 * 0.68 * κ
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let D₀ := r * (39.6812 - 9.8865 * x)
    let Y := 7 * A + lam + V₀ / 6 - D₀ - 11.5 * p * r - 2
    let Z := 7 * A - 7 * lam + 14.1 * s - D₀ - 11.5 * p * r - 2 - 4.42 * r
    5.81544 + 7.98 * s ≤ A ∧
      selfHBY p r ≤ Y - 0.42 - (26 + 5.28 * s) ∧
      selfHBZ p r ≤ Z - 0.42 ∧
      selfHBY p r + 32.37 + 24.07 * s ≤ Y - 10.81 * x - 15 + (31.76 + 7.98 * s) ∧
      selfHBZ p r + 21.37 + 18.79 * s ≤ Z - 10.81 * x + (31.76 + 7.98 * s) := by
  intro s x κ A lam V₀ D₀ Y Z
  have ha : 5.81544 + 7.98 * s ≤ A := by unfold A x; linarith only
  have hs : s ≤ 1 := pow_le_one₀ hr hr'
  have h₄ := mul_le_mul_of_nonneg_left hs (sq_nonneg r)
  have h₆ := mul_le_mul_of_nonneg_left hs (sq_nonneg (r ^ 2))
  unfold s at h₄ h₆
  have hy : selfHBY p r ≤ Y - 0.42 - (26 + 5.28 * s) := by
    unfold selfHBY Y V₀ D₀ lam κ x s
    unfold s at ha
    linarith only [ha, hr, sq_nonneg r, pow_nonneg hr 3, h₄, h₆]
  have hz : selfHBZ p r ≤ Z - 0.42 := by
    unfold selfHBZ Z D₀ lam κ x s
    unfold s at ha
    linarith only [ha, hr, sq_nonneg r, pow_nonneg hr 3, h₄]
  refine ⟨ha, hy, hz, ?_, ?_⟩
  · unfold x
    linarith only [hy]
  · unfold x
    linarith only [hz]

/-- The margins left in the odd terms of (HB) after spending (OC1). -/
theorem self_hb_odd {p r : ℝ} (hp : p ≤ 1) (hr : 0 ≤ r) :
    selfOCY r + 7 ≤ selfHBY p r + 32.37 + 24.07 * r ^ 2 - 2.40 ∧
      selfOCZ r + 5.6 ≤ selfHBZ p r + 21.37 + 18.79 * r ^ 2 - 2.40 := by
  unfold selfOCY selfOCZ selfHBY selfHBZ
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hp hr]

end HarmonicMap
