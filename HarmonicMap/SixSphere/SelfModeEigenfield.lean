module

public import HarmonicMap.SixSphere.SelfModeRealize
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# From projected eigenrelations to pointwise rotations

III.2C.1, `main.tex` lines 11214–11248. Positivity of the normalized
measure on open subsets upgrades the equality for the chosen smooth
representative from almost everywhere to every point.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



/-- Transfer a projected rotation identity to a smooth eigenfield. -/
theorem self_mode_eigenfield {i : ℕ} {b : Fin 6 → 𝓛} (hb : ∀ a, b a ∈ sphericalHarmonic 5 i)
    (ρ : ℝ) (hr : ∀ B : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt B) {0}ᶜ →
      (∀ a, harmonicProj 5 i (fun η => B η a) = b a) →
      ∀ a, harmonicProj 5 i (fun η => currentOperator B η a) = ρ • b a) :
    ∃ B : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt B) {0}ᶜ ∧
      (∀ a, ⇑(b a) =ᵐ[σ] fun η => B η a) ∧ ∀ η : 𝕋, currentOperator B η = ρ • B η := by
  obtain ⟨B, hB, hp, he, hR, hc⟩ := self_mode_realize hb
  have : (sphereMeasure 𝔽).IsOpenPosMeasure := by
    unfold sphereMeasure
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  refine ⟨B, hB, he, fun η => ?_⟩
  ext a
  have h₁ : (fun ξ : 𝕋 => currentOperator B ξ a) =ᵐ[σ] fun ξ => ρ * B ξ a := by
    have h := hR a
    rw [hr B hB hp a] at h
    filter_upwards [h, Lp.coeFn_smul ρ (b a), he a] with ξ h₁ h₂ h₃
    rw [← h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul]
  have h₂ := continuous_sphere_restrict hB.continuousOn
  have h₃ : Continuous (fun ξ : 𝕋 => ρ * B ξ a) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp h₂)
  exact congrFun (Measure.eq_of_ae_eq h₁ (hc a) h₃) η

end HarmonicMap
