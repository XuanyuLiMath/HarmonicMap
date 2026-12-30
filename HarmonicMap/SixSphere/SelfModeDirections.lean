module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeLine
import HarmonicMap.Sphere.LadderPolar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining the two directions in the adjacent angular form

III.2C.3, `main.tex` lines 11439–11442. Separate the contributions of
the two ambient vectors and apply Cauchy–Schwarz with weights 12 and 160.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem interaction_add (w d e w' d' e' : 𝔽) (x y : Fin 6 → 𝓛) :
    selfModeInteraction (w + w') (d + d') (e + e') x y =
      selfModeInteraction w d e x y + selfModeInteraction w' d' e' x y := by
  simp only [selfModeInteraction, selfModeProduct, selfModeAxis, sphereMul_add, PiLp.add_apply,
    add_smul, sum_add_distrib, inner_add_left, inner_add_right]
  ring

private theorem direction_bound (b : 𝔽) {w d e C : ℝ} {x y : Fin 6 → 𝓛}
    (h : ∀ a : 𝔽, ‖a‖ = 1 → |selfModeInteraction (w • a) (d • a) (e • a) x y| ≤ C) :
    |selfModeInteraction (w • b) (d • b) (e • b) x y| ≤ ‖b‖ * C := by
  obtain ⟨a, ha, he⟩ : ∃ a : 𝔽, ‖a‖ = 1 ∧ ‖b‖ • a = b := by
    by_cases hb : b = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hb]⟩
    · exact ⟨‖b‖⁻¹ • b, norm_smul_inv_norm hb, smul_inv_smul₀ (norm_ne_zero_iff.mpr hb) b⟩
  have hs : selfModeInteraction (w • b) (d • b) (e • b) x y =
      ‖b‖ * selfModeInteraction (w • a) (d • a) (e • a) x y := by
    conv_lhs => rw [← he, ← mul_smul, ← mul_smul, ← mul_smul]
    rw [self_mode_line, self_mode_line]
    ring
  rw [hs, abs_mul, abs_of_nonneg (norm_nonneg b)]
  exact mul_le_mul_of_nonneg_left (h a ha) (norm_nonneg b)

private theorem directions_cauchy (s t Cb Cv σ : ℝ) (hσ : 12 * s ^ 2 + 160 * t ^ 2 ≤ σ) :
    s * Cb + t * Cv ≤ Real.sqrt (Cb ^ 2 / 12 + Cv ^ 2 / 160) * Real.sqrt σ := by
  have h₀ : 0 ≤ σ := le_trans (by positivity) hσ
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h₀]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hσ (by positivity))
  linarith only [sq_nonneg (40 * t * Cb - 3 * s * Cv)]

/-- Two independent unit-direction bounds before choosing the weights of (OC3). -/
theorem self_mode_directions_raw (b v : 𝔽)
    (w₁ d₁ e₁ w₂ d₂ e₂ Cb Cv : ℝ) (x y : Fin 6 → 𝓛)
    (hb : ∀ a : 𝔽, ‖a‖ = 1 → |selfModeInteraction (w₁ • a) (d₁ • a) (e₁ • a) x y| ≤ Cb)
    (hv : ∀ a : 𝔽, ‖a‖ = 1 → |selfModeInteraction (w₂ • a) (d₂ • a) (e₂ • a) x y| ≤ Cv) :
    |selfModeInteraction (w₁ • b + w₂ • v) (d₁ • b + d₂ • v) (e₁ • b + e₂ • v) x y| ≤
      ‖b‖ * Cb + ‖v‖ * Cv := by
  rw [interaction_add]
  refine (abs_add_le _ _).trans ?_
  exact add_le_add (direction_bound b hb) (direction_bound v hv)

/-- Unit-direction bounds combine with the weighted budget for the two vectors. -/
theorem self_mode_directions (b v : 𝔽) (σ : ℝ) (hσ : 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2 ≤ σ)
    (w₁ d₁ e₁ w₂ d₂ e₂ Cb Cv : ℝ) (x y : Fin 6 → 𝓛)
    (hb : ∀ a : 𝔽, ‖a‖ = 1 → |selfModeInteraction (w₁ • a) (d₁ • a) (e₁ • a) x y| ≤ Cb)
    (hv : ∀ a : 𝔽, ‖a‖ = 1 → |selfModeInteraction (w₂ • a) (d₂ • a) (e₂ • a) x y| ≤ Cv) :
    |selfModeInteraction (w₁ • b + w₂ • v) (d₁ • b + d₂ • v) (e₁ • b + e₂ • v) x y| ≤
      Real.sqrt (Cb ^ 2 / 12 + Cv ^ 2 / 160) * Real.sqrt σ := by
  exact (self_mode_directions_raw b v w₁ d₁ e₁ w₂ d₂ e₂ Cb Cv x y hb hv).trans
    (directions_cauchy ‖b‖ ‖v‖ Cb Cv σ hσ)

end HarmonicMap
