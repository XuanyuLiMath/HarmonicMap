module

public import HarmonicMap.SixSphere.SelfShortMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The leading terms after the first energy improvement

III.1.9, (25) and the multiplier β = .47 before (G3).
Keep the same cubic coefficient and spread gain in the three estimates.
-/

public section

namespace HarmonicMap

/-- **(25)** and the lower bound for the subsequent β = .47 comparison. -/
theorem self_short_leading (β γ : ℝ) {z d J : ℝ} (hz : 0 < z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) (hJ : J ≤ 1.005) :
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let F₀ := 4 / (1 - 13 * z / 54) - L / 18 - 3.5 * b₂ - 0.8 * a ^ 2 * (1 + 2 * z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
    let A := 21 * d / (9 + 23 * d)
    let F := β * F₀ + (0.852 + 0.308 * A - 0.02 * z - β * F₁
        + γ * (23 / 11 - J - z / 66)) * (d / z) - (0.66 + 14 / 11 * γ)
    (β = 0.30 → γ = 0.02 →
      1.2 / (1 - 0.2407 * z) - 1.600 - 0.0056 * z +
        ((0.2399 + 0.308 * A) / z - 0.0336) * d ≤ F) ∧
    (β = 0.42 → γ = 0.08 →
      1.68 / (1 - 0.2407 * z) - 2.0422 - 0.00782 * z +
        ((0.051 + 0.308 * A) / z - 0.03978) * d ≤ F) ∧
    (β = 0.47 → γ = 0.08 →
      1.88 / (1 - 0.2407 * z) - 2.1946 - 0.00875 * z +
        ((-0.0543 + 0.308 * A) / z - 0.042) * d ≤ F) := by
  intro a h₀ b₂ T L F₀ F₁ A F
  have hc : 4 / (1 - 0.2407 * z) ≤ 4 / (1 - 13 * z / 54) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz']) (by linarith only [hz])
  have ha : 1.2 / (1 - 0.2407 * z) ≤ 0.30 * (4 / (1 - 13 * z / 54)) := by
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hb : 1.68 / (1 - 0.2407 * z) ≤ 0.42 * (4 / (1 - 13 * z / 54)) := by
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hd' : 1.88 / (1 - 0.2407 * z) ≤ 0.47 * (4 / (1 - 13 * z / 54)) := by
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hm := div_nonneg hd hz.le
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  have hx (v c : ℝ) : (v / z - c) * d = v * (d / z) - c * d := by ring
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl rfl <;>
    dsimp only [F, F₀, F₁, L, T, h₀, b₂, a] <;> rw [hx] <;>
    linarith only [ha, hb, hd', hz, hd, hm, he, mul_le_mul_of_nonneg_right hJ hm]

end HarmonicMap
