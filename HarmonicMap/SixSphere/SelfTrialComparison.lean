module

public import HarmonicMap.SixSphere.SelfTrialRadial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comparison integrals of the trial profiles

III.2A.3, `main.tex` lines 10654–10710. Evaluate the entries on powers
of the radius using the moment recurrence. Combine the strong and weak
columns before specializing any of the four trial coefficients.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The comparison matrix on `r, r³`, the singular entries and the two profile values. -/
theorem self_trial_comparison_entries (a : 𝔼) (ha : ‖a‖ = 1) (b₀ : ℝ) :
    let M := fun i : ℝ => ∫ ξ : 𝕊, Real.sqrt (1 - ⟪(ξ : 𝔼), a⟫ ^ 2) ^ i ∂μ
    let I := fun m i j : ℝ => (i * j - m) * M (i + j - 2) + (25 / 4 - i * j) * M (i + j)
    let v := fun m j => (1 + b₀) * I m 1 j - b₀ * I m 3 j
    let V := fun m => (1 + b₀) * v m 1 - b₀ * v m 3
    let R := 75 * Real.pi / 256
    let k := fun ξ : 𝕊 => 1 + b₀ * ⟪(ξ : 𝔼), a⟫ ^ 2
    I 5 1 1 = 1 / 2 ∧ I 5 1 3 = 16 / 21 ∧ I 5 3 1 = 16 / 21 ∧ I 5 3 3 = 8 / 7 ∧
      I 5 0 0 = 0 ∧ I 3 0 0 = 5 / 2 ∧ I 3 (-1) (-1) = 45 / 16 ∧ I 3 (-1) 0 = 2.7 * R ∧
      v 3 (-1) = 9 / 4 * (1 + b₀ / 7) ∧
      10 * v 3 0 + 2 * v 5 0 = (27 + 11 * b₀ / 8) * R ∧
      V 5 = 1 / 2 - 11 * b₀ / 21 + 5 * b₀ ^ 2 / 42 ∧
      V 3 = V 5 + 2 * (∫ ξ, k ξ ^ 2 ∂μ) ∧
      (∫ ξ, k ξ ^ 2 ∂μ) = 1 + 2 * b₀ / 7 + b₀ ^ 2 / 21 := by
  intro M I v V R k
  have hm : M (-4) = 15 / 8 ∧ M (-3) = 8 / 5 * R ∧ M (-2) = 5 / 4 ∧ M (-1) = 6 / 5 * R ∧
      M 0 = 1 ∧ M 1 = R ∧ M 2 = 6 / 7 ∧ M 3 = 7 / 8 * R ∧ M 4 = 16 / 21 ∧
      M 6 = 160 / 231 := self_trial_radial a ha
  obtain ⟨hn₄, hn₃, hn₂, hn₁, h₀, h₁, h₂, h₃, h₄, h₆⟩ := hm
  have hk : (∫ ξ, k ξ ^ 2 ∂μ) = 1 + 2 * b₀ / 7 + b₀ ^ 2 / 21 :=
    (self_trial_radial_polynomial a ha b₀).2.1
  have h₁₁ : I 5 1 1 = 1 / 2 := by norm_num [I, h₀, h₂]
  have h₁₃ : I 5 1 3 = 16 / 21 := by norm_num [I, h₂, h₄]
  have h₃₁ : I 5 3 1 = 16 / 21 := by norm_num [I, h₂, h₄]
  have h₃₃ : I 5 3 3 = 8 / 7 := by norm_num [I, h₄, h₆]
  refine ⟨h₁₁, h₁₃, h₃₁, h₃₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hk⟩
  · norm_num [I, hn₂, h₀]
  · norm_num [I, hn₂, h₀]
  · norm_num [I, hn₄, hn₂]
  · norm_num [I, hn₃, hn₁]
    ring
  · norm_num [v, I, hn₂, h₀, h₂]
    ring
  · norm_num [v, I, hn₁, h₁, h₃]
    ring
  · simp only [V, v, h₁₁, h₁₃, h₃₁, h₃₃]
    ring
  · rw [hk]
    norm_num [V, v, I, h₀, h₂, h₄, h₆]
    ring

/-- The weighted comparison sum equals the displayed value `H_*` for general coefficients. -/
theorem self_trial_comparison_sum (a : 𝔼) (ha : ‖a‖ = 1) (a₀ d b₀ γ : ℝ)
    (hγ : 0 < 1 + γ) :
    let M := fun i : ℝ => ∫ ξ : 𝕊, Real.sqrt (1 - ⟪(ξ : 𝔼), a⟫ ^ 2) ^ i ∂μ
    let I := fun m i j : ℝ => (i * j - m) * M (i + j - 2) + (25 / 4 - i * j) * M (i + j)
    let v := fun m j => (1 + b₀) * I m 1 j - b₀ * I m 3 j
    let V := fun m => (1 + b₀) * v m 1 - b₀ * v m 3
    let R := 75 * Real.pi / 256
    5 * (V 3 + a₀ ^ 2 * I 3 (-1) (-1) + d ^ 2 * I 3 0 0 + 2 * a₀ * v 3 (-1) -
      2 * d * v 3 0 - 2 * a₀ * d * I 3 (-1) 0) +
      ((1 + γ) * V 5 + d ^ 2 / (1 + γ) * I 5 0 0 - 2 * d * v 5 0) =
      12.5 * d ^ 2 - d * R * (27 * (1 + a₀) + 11 * b₀ / 8) +
      13 - 2 * b₀ / 7 + 25 * b₀ ^ 2 / 21 + 22.5 * a₀ * (1 + b₀ / 7) +
      225 / 16 * a₀ ^ 2 + γ * (1 / 2 - 11 * b₀ / 21 + 5 * b₀ ^ 2 / 42) := by
  intro M I v V R
  let k := fun ξ : 𝕊 => 1 + b₀ * ⟪(ξ : 𝔼), a⟫ ^ 2
  have he : I 5 0 0 = 0 ∧ I 3 0 0 = 5 / 2 ∧ I 3 (-1) (-1) = 45 / 16 ∧
      I 3 (-1) 0 = 2.7 * R ∧ v 3 (-1) = 9 / 4 * (1 + b₀ / 7) ∧
      10 * v 3 0 + 2 * v 5 0 = (27 + 11 * b₀ / 8) * R ∧
      V 5 = 1 / 2 - 11 * b₀ / 21 + 5 * b₀ ^ 2 / 42 ∧
      V 3 = V 5 + 2 * (∫ ξ, k ξ ^ 2 ∂μ) ∧
      (∫ ξ, k ξ ^ 2 ∂μ) = 1 + 2 * b₀ / 7 + b₀ ^ 2 / 21 :=
    (self_trial_comparison_entries a ha b₀).2.2.2.2
  obtain ⟨h₅, h₃, hi, hj, hv, hw, hV, hW, hk⟩ := he
  have hz : d ^ 2 / (1 + γ) * I 5 0 0 = 0 := by
    rw [div_mul_eq_mul_div, div_eq_iff hγ.ne', h₅, mul_zero, zero_mul]
  rw [hz, h₃, hi, hj, hv, hW, hV, hk]
  linear_combination -d * hw

end HarmonicMap
