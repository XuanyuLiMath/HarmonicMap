module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The leading terms for the positive diagonal comparison

III.1.13, `main.tex` lines 7758–7760 and 7846–7849. Bound the center
of the variance estimate and the rational part of (J3).
-/

open scoped Real

public section

namespace HarmonicMap

/-- Center of the variance estimate for (J3). -/
theorem self_z_radius {s μ d aStar : ℝ} (hs : 0 < s) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hd : d ≤ 0.36) (hlo : √s / μ ≤ aStar) (hhi : aStar ≤ √(s * (1 + 2 * d / 9))) :
    let a : ℝ := 0.58
    let c : ℝ := 1.6
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a)
    let G := fun β γ : ℝ => (0.36 + 3 * γ / 11) + β * T₀
    let W := fun β γ : ℝ =>
      52.5 * (β * a ^ 2) + 16 * G β γ + 135 / 11 * (0.44 + 2 * γ)
    let Lc := fun β : ℝ => 62.5 * β * a * c
    let r := fun β γ : ℝ => (28 * G β γ * μ + Lc β * aStar / √s) / (2 * W β γ)
    0.885 < r 0.4 0.02 ∧ r 0.4 0.02 < 1 := by
  have hs' := Real.sqrt_pos.mpr hs
  have hα0 : 1 / μ ≤ aStar / √s := by
    rw [le_div_iff₀ hs']
    exact (le_of_eq (by ring)).trans hlo
  have hα1 : aStar / √s ≤ 1.04 := by
    rw [div_le_iff₀ hs']
    refine hhi.trans ?_
    rw [Real.sqrt_mul hs.le, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hs'.le
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [hd]
  have hα : 2 - μ ≤ aStar / √s := by
    refine le_trans ?_ hα0
    rw [le_div_iff₀ hμ0]
    linarith only [sq_nonneg (μ - 1)]
  dsimp only
  simp only [mul_div_assoc _ aStar]
  rw [lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  constructor <;> linarith only [hμ1, hα, hα1]

/-- The rounded free term and coefficient of the spread, including the
constant charge from the projection reserve. -/
theorem self_z_leading {z d J : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44) (hd : 0 ≤ d)
    (hj : J ≤ 7 / 11 + 14 / 99 * 1.89) :
    let β : ℝ := 0.4
    let γ : ℝ := 0.02
    let a : ℝ := 0.58
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let F₀ := 4 / (1 - 13 * z / 54) - L / 18 - 3.5 * b₂ - 0.8 * a ^ 2 * (1 + 2 * z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
    let A := 21 * d / (9 + 23 * d)
    let F := β * F₀ + (0.852 + 0.308 * A - 0.02 * z - β * F₁
        + γ * (23 / 11 - J - z / 66)) * (d / z) - (0.66 + 14 / 11 * γ)
    1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
      (0.0023 + 0.308 * A) * d / z - 0.0375 * d ≤ F - 0.005 := by
  intro β γ a h₀ b₂ T L F₀ F₁ A F
  have hc : 4 / (1 - 0.2407 * z) ≤ 4 / (1 - 13 * z / 54) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz']) (by linarith only [hz])
  have hβ : 1.6 / (1 - 0.2407 * z) ≤ 0.4 * (4 / (1 - 13 * z / 54)) :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hm := div_nonneg hd hz.le
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  rw [mul_div_assoc (0.0023 + 0.308 * A)]
  dsimp only [F, F₀, F₁, L, T, h₀, b₂, a, β, γ]
  linarith only [hβ, hz, hd, hm, he, mul_le_mul_of_nonneg_right hj hm]

end HarmonicMap
