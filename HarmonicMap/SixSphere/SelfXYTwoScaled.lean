module

public import HarmonicMap.SixSphere.SelfXYTwo
import Mathlib.Tactic.Positivity

/-!
# Seventh-column multiplier in an arbitrary strong direction

III.4C.1, (XY2) and the estimate of the angular mean in `main.tex`.
Rescale both estimates by the norm of the strong direction.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The angular multiplier and its mean, allowing the zero direction. -/
theorem self_xy_two {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    {D k : ℝ} (hk : 0 < k) (hu : 0 ≤ D / (3 * k)) (hu' : D / (3 * k) ≤ 2.27)
    (j : 𝔽) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let F := ∫ η : 𝕋, B η ∂σ
    let T := fun η : 𝕋 => ∑ i, ⟪fderiv ℝ (homExt B) η (e i), e i⟫
    let Ψ := fun η : 𝕋 => D * (⟪(η : 𝔽), B η⟫ - ⟪(η : 𝔽), F⟫) - 3 * k * T η
    let E := ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ
    (∫ η : 𝕋, (⟪(η : 𝔽), j⟫ * Ψ η) ^ 2 ∂σ) ≤ (3 * k) ^ 2 * 1.5 * E * ‖j‖ ^ 2 ∧
      (∫ η : 𝕋, ⟪(η : 𝔽), j⟫ * Ψ η ∂σ) ^ 2 ≤
        (D - 18 * k) ^ 2 * (5 / 432) * E * ‖j‖ ^ 2 := by
  intro e F T Ψ E
  by_cases hj : j = 0
  · simp [hj]
  let a := ‖j‖⁻¹ • j
  have hn : ‖j‖ ≠ 0 := norm_ne_zero_iff.mpr hj
  have ha : ‖a‖ = 1 := by
    rw [show a = ‖j‖⁻¹ • j from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn]
  have he (η : 𝕋) : ⟪(η : 𝔽), j⟫ * Ψ η = (⟪(η : 𝔽), a⟫ * Ψ η) * ‖j‖ := by
    rw [mul_right_comm (⟪(η : 𝔽), a⟫ : ℝ), mul_comm _ ‖j‖, ← real_inner_smul_right]
    unfold a
    rw [smul_inv_smul₀ hn j]
  obtain ⟨h₁, h₂⟩ := self_xy_two_unit hB hk hu hu' ha
  constructor
  · simp only [he, mul_pow _ ‖j‖, integral_mul_const]
    exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
  · simp only [he, integral_mul_const, mul_pow]
    exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

end HarmonicMap
