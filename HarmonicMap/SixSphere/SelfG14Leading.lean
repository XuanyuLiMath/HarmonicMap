module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Leading terms from the unshifted trial

III.1.22, `main.tex` lines 9416–9528. Retain the pair contribution
and round the scalar terms before charging the projection.
-/

open scoped Real

public section

namespace HarmonicMap

/-- (JW0) contributes at least .098 times the pair ratio in (J9). -/
theorem self_g_fourteen_leading {z d J R : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44)
    (hd : 0 ≤ d) (hd' : d ≤ 0.226) (hR : 0 ≤ R) :
    let β : ℝ := 0.68
    let γ : ℝ := 0
    let a : ℝ := 0.59
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let F₀ := 4 / (1 - 13 * z / 54) - L / 18 - 3.5 * b₂ - 0.8 * a ^ 2 * (1 + 2 * z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
    let A := 21 * d / (9 + 23 * d)
    let F := β * F₀ + (0.852 + 0.308 * A - 0.02 * z - β * F₁
        + γ * (23 / 11 - J - z / 66)) * (d / z) - (0.66 + 14 / 11 * γ)
    let v := 175 * β * a ^ 2 / 66
    let Y := 0.308 * (3 - 2 * A) ^ 2 / 3 * ((1 + 2 * v) / (9 + 6 * v)) * (d / z * R)
    2.72 / (1 - 0.2407 * z) - 2.6542 - 0.0141 * z +
      (-0.6605 + 0.308 * A + 0.098 * R) * d / z - 0.0489 * d ≤ F + Y := by
  intro β γ a h₀ b₂ T L F₀ F₁ A F v Y
  have hc : 4 / (1 - 0.2407 * z) ≤ 4 / (1 - 13 * z / 54) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz']) (by linarith only [hz])
  have hβ : 2.72 / (1 - 0.2407 * z) ≤ 0.68 * (4 / (1 - 13 * z / 54)) :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hm := div_nonneg hd hz.le
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  have hA : A ≤ 0.335 := by
    unfold A
    rw [div_le_iff₀ (by linarith only [hd])]
    linarith only [hd']
  have hY : 0.098 * (d / z * R) ≤ Y := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hm hR)
    have hsq := pow_le_pow_left₀ (show 0 ≤ 3 - 2 * (0.335 : ℝ) by norm_num)
      (show 3 - 2 * 0.335 ≤ 3 - 2 * A by linarith only [hA]) 2
    dsimp only [v, β, a]
    linarith only [hsq]
  have hx (v : ℝ) : v * d / z = v * (d / z) := by ring
  rw [hx (-0.6605 + 0.308 * A + 0.098 * R)]
  dsimp only [F, F₀, F₁, L, T, h₀, b₂, a, β, γ]
  linarith only [hβ, hz, hd, hm, he, hY]

end HarmonicMap
