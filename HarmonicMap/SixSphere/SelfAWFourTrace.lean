module

public import HarmonicMap.SixSphere.SelfModeTrace
import HarmonicMap.SixSphere.SelfAWFourContinuous
import HarmonicMap.Calculus.HomExt

/-!
# Integrating the mixed angular derivative

III.4C.2 of `main.tex`, (4C.4). On each angular sphere use
integration by parts with the constant function first. The
mean cancels in the remaining derivative term.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

variable {B : 𝔽 → 𝔽} {y : 𝔽 → ℝ}

private theorem aw_four_deriv (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) :
    let G := fun η : 𝕋 => (⟪(η : 𝔽), B η⟫ : ℝ)
    let H := fun η : 𝕋 => (⟪(η : 𝔽), currentOperator B η⟫ : ℝ)
    (∫ η : 𝕋, fderiv ℝ (homExt y) η (B η) ∂σ) =
      5 * (∫ η, G η * y η ∂σ) - ∫ η, H η * y η ∂σ := by
  intro G H
  have cg : Continuous G := continuous_subtype_val.inner
    (continuous_sphere_restrict hB.continuousOn)
  have ch : Continuous H := continuous_subtype_val.inner (self_aw_four_continuous hB)
  have cy := continuous_sphere_restrict hy.continuousOn
  have ig : Integrable (fun η => G η * y η) σ := integrable_sphere_of_continuous 5 _ (cg.mul cy)
  have ih : Integrable (fun η => H η * y η) σ := integrable_sphere_of_continuous 5 _ (ch.mul cy)
  rw [self_mode_divergence hB hy, ← integral_const_mul, ← integral_sub (ig.const_mul _) ih]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  simp only [self_mode_trace hB η, G, H, sub_mul, mul_assoc]

/-- The current contraction integrates to five times the ordinary contraction. -/
theorem self_aw_four_trace (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) :
    let G := fun η : 𝕋 => (⟪(η : 𝔽), B η⟫ : ℝ)
    let H := fun η : 𝕋 => (⟪(η : 𝔽), currentOperator B η⟫ : ℝ)
    (∫ η, H η ∂σ) = 5 * (∫ η, G η ∂σ) ∧
    (∫ η : 𝕋, fderiv ℝ (homExt y) η (B η) ∂σ) =
      5 * (∫ η, G η * y η ∂σ) - ∫ η, H η * y η ∂σ := by
  intro G H
  refine ⟨?_, aw_four_deriv hB hy⟩
  have hc : homExt (fun _ : 𝔽 => (1 : ℝ)) = fun _ => 1 := rfl
  have h := aw_four_deriv (y := fun _ => 1) hB (by rw [hc]; exact contDiffOn_const)
  change (∫ η : 𝕋, fderiv ℝ (homExt (fun _ : 𝔽 => (1 : ℝ))) η (B η) ∂σ) =
    5 * (∫ η, G η * 1 ∂σ) - ∫ η, H η * 1 ∂σ at h
  simp only [hc, fderiv_const_apply, zero_apply, integral_zero, mul_one] at h
  exact (sub_eq_zero.mp h.symm).symm

end HarmonicMap
