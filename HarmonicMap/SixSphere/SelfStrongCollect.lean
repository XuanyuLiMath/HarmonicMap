module

public import HarmonicMap.SixSphere.SelfTrialCollect
import Mathlib.Tactic.Ring

/-!
# Collecting the strong correction

III.2B.1, `main.tex` lines 10862–10883 and 10934–10988. Combine
the eight entries of the mixed term and check all coefficients before
passing to angular variables.
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- Pointwise arithmetic in the two densities (AF) and (XY). -/
theorem self_strong_coefficients (z f y τ p D E d α Λ h K : ℝ) :
    let b₀ : ℝ := 0.10
    let k := 1 + b₀ * z ^ 2
    let dk := 6 - 2 * b₀ + 24 * b₀ * z ^ 2
    let w := h + (z ^ 2 - 1 / 7) * K
    let G := -37.5 * d * p + 31.25 * (k * τ + (α * z - w) * y) * p
    let R := 10 * k * p + (3.5 + 8 * b₀ - 88.5 * b₀ * z ^ 2) * f * τ
    let W := f * (37.5 * h + (18.5 / 7 - 38.5 * z ^ 2) * K) * y
    let L := 2.25 * (7 * f * τ - p)
    let P := f * z * y
    let B := 6.25 * (k * τ * p + y ^ 2 * (k * f))
    let Q := 2 * k * p + (-1.75 + 2 * b₀ - 23.75 * b₀ * z ^ 2) * f * τ
    let N := y ^ 2 * (f * (3 * D - dk * τ) + E)
    let S := -75 * d * p - 2 * (8.67 + 1.02 * z ^ 2) * p +
      (63.75 * k * p * τ - (29.71 - 18.175 * z ^ 2) * f * τ)
    let X := 62.5 * (α * z - w) * y * p +
      2 * f * y * (37.5 * h + (18.5 / 7 - 38.5 * z ^ 2) * K - (3.5 + 7 * Λ) * α * z) +
      2 * 0.10 * y ^ 2 * (6.25 * k * f - f * (3 * D - dk * τ) - E)
    2 * (G - (R - W + 0.68 * L + α * (3.5 * P)) + 0.10 * (B - (Q + N)) -
      (α * Λ / 2.25) * (7 * 2.25 * P)) = S + X := by
  dsimp only
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The integrated expression for the three pairings of the strong array. -/
theorem self_strong_collect (α Λ : ℝ) {G R W L P B Q N : Ω → ℝ}
    (iG : Integrable G μ) (iR : Integrable R μ) (iW : Integrable W μ) (iL : Integrable L μ)
    (iP : Integrable P μ) (iB : Integrable B μ) (iQ : Integrable Q μ) (iN : Integrable N μ) :
    let M := fun t => 2 * (G t - (R t - W t + 0.68 * L t + α * (3.5 * P t)) +
      0.10 * (B t - (Q t + N t)) -
      (α * Λ / 2.25) * (7 * 2.25 * P t))
    Integrable M μ ∧ (∫ t, M t ∂μ) =
      2 * ((∫ t, G t ∂μ) - ((∫ t, R t ∂μ) - (∫ t, W t ∂μ) +
        0.68 * (∫ t, L t ∂μ) + α * (3.5 * ∫ t, P t ∂μ)) +
        0.10 * ((∫ t, B t ∂μ) - ((∫ t, Q t ∂μ) + ∫ t, N t ∂μ)) -
        (α * Λ / 2.25) * (7 * 2.25 * ∫ t, P t ∂μ)) := by
  have h₁ := self_trial_plus (self_trial_plus (self_trial_minus (self_trial_term iR)
    (self_trial_term iW)) (self_trial_scale 0.68 (self_trial_term iL)))
    (self_trial_scale α (self_trial_scale 3.5 (self_trial_term iP)))
  have h₂ := self_trial_scale 0.10 (self_trial_minus (self_trial_term iB)
    (self_trial_plus (self_trial_term iQ) (self_trial_term iN)))
  have h₃ := self_trial_scale (α * Λ / 2.25) (self_trial_scale (7 * 2.25) (self_trial_term iP))
  exact self_trial_scale 2 (self_trial_minus (self_trial_plus
    (self_trial_minus (self_trial_term iG) h₁) h₂) h₃)

end HarmonicMap
