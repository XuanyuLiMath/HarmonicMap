module

public import HarmonicMap.SixSphere.SelfAngularCurrent
import HarmonicMap.SixSphere.SelfModeCommutator

/-!
# Symmetry of the rotation operator between angular modes

III.2C.3, `main.tex` lines 11339–11362. Move the rotation operator
across the real inner product and commute it past a linear multiplier
to recover the difference of the two contraction integrals.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The rotation operator is symmetric for the angular integral pairing. -/
theorem self_mode_symmetric {B C : 𝔽 → 𝔽}
    (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (hC : ContDiffOn ℝ ∞ (homExt C) {0}ᶜ) :
    (∫ η : 𝕋, ⟪B η, currentOperator C η⟫ ∂σ) =
      ∫ η : 𝕋, ⟪currentOperator B η, C η⟫ ∂σ := by
  rw [(self_angular_current hB hC).2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η => real_inner_comm _ _)

/-- The signed relation `(τ - ρ) T₁ = I₂ - I₁`, tested in an arbitrary direction. -/
theorem self_mode_signed {B C : 𝔽 → 𝔽}
    (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (hC : ContDiffOn ℝ ∞ (homExt C) {0}ᶜ)
    (ρ τ : ℝ) (hρ : ∀ η : 𝕋, currentOperator B η = ρ • B η)
    (hτ : ∀ η : 𝕋, currentOperator C η = τ • C η) (a : 𝔽) :
    (τ - ρ) * (∫ η : 𝕋, ⟪(η : 𝔽), a⟫ * ⟪B η, C η⟫ ∂σ) =
      (∫ η : 𝕋, ⟪(η : 𝔽), C η⟫ * ⟪B η, a⟫ ∂σ) -
        ∫ η : 𝕋, ⟪(η : 𝔽), B η⟫ * ⟪C η, a⟫ ∂σ := by
  let W := fun w => (⟪w, a⟫ : ℝ) • B w
  let X := fun η : 𝕋 => ⟪(η : 𝔽), a⟫ * ⟪B η, C η⟫
  let I₂ := fun η : 𝕋 => ⟪(η : 𝔽), C η⟫ * ⟪B η, a⟫
  let I₁ := fun η : 𝕋 => ⟪(η : 𝔽), B η⟫ * ⟪C η, a⟫
  have hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ :=
    ((contDiffOn_homExt_clm (d := 5) (ContinuousLinearMap.id ℝ 𝔽)).inner ℝ
      (contDiffOn_const (c := a))).smul hB
  have cb := continuous_sphere_restrict hB.continuousOn
  have cc := continuous_sphere_restrict hC.continuousOn
  have cw : Continuous (fun η : 𝕋 => (η : 𝔽)) := continuous_subtype_val
  have ix : Integrable X σ := integrable_sphere_of_continuous 5 _
    ((cw.inner continuous_const).mul (cb.inner cc))
  have i₂ : Integrable I₂ σ := integrable_sphere_of_continuous 5 _
    ((cw.inner cc).mul (cb.inner continuous_const))
  have i₁ : Integrable I₁ σ := integrable_sphere_of_continuous 5 _
    ((cw.inner cb).mul (cc.inner continuous_const))
  have hl (η : 𝕋) : ⟪W η, currentOperator C η⟫ = τ * X η := by
    unfold W X
    rw [hτ, real_inner_smul_right, real_inner_smul_left]
  have hr (η : 𝕋) : ⟪currentOperator W η, C η⟫ = ρ * X η + I₂ η - I₁ η := by
    unfold W X I₂ I₁
    rw [self_mode_commutator hB a η, hρ, inner_sub_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm (C η) a]
    ring
  have hs := self_mode_symmetric hW hC
  simp only [hl, hr] at hs
  have iadd : Integrable (fun η => ρ * X η + I₂ η) σ := (ix.const_mul ρ).add i₂
  rw [integral_const_mul, integral_sub iadd i₁,
    integral_add (ix.const_mul ρ) i₂, integral_const_mul] at hs
  change (τ - ρ) * (∫ η, X η ∂σ) = (∫ η, I₂ η ∂σ) - ∫ η, I₁ η ∂σ
  rw [sub_mul, hs]
  ring

end HarmonicMap
