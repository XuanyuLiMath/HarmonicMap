module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeForm
import HarmonicMap.SixSphere.SelfModeSymmetric
import HarmonicMap.Sphere.TensorStep

/-!
# Rotation eigenvalues in the adjacent traces

III.2C.4 (HT2), `main.tex` lines 11467–11482. Testing a contraction
against a scalar field inserts the projected coordinate products.
Symmetry moves the rotation operator onto this test field.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

private theorem pair_dot {i : ℕ} {B C : 𝔽 → 𝔽} {x : Fin 6 → 𝓛} {φ : 𝓛}
    (hx : ∀ k, x k ∈ sphericalHarmonic 5 i)
    (hX : ∀ k, ⇑(x k) =ᵐ[σ] fun η => B η k)
    (hC : ∀ k, ⇑(degreeStep 5 i k φ) =ᵐ[σ] fun η => C η k) :
    (∫ η : 𝕋, ⟪B η, C η⟫ ∂σ) = ⟪selfModeContract x, φ⟫ := by
  have he : (fun η : 𝕋 => ⟪B η, C η⟫) =ᵐ[σ]
      fun η => ∑ k, degreeStep 5 i k φ η * x k η := by
    have hb : ∀ᵐ η ∂σ, ∀ k, x k η = B η k := ae_all_iff.mpr hX
    have hc : ∀ᵐ η ∂σ, ∀ k, degreeStep 5 i k φ η = C η k := ae_all_iff.mpr hC
    filter_upwards [hb, hc] with η h₁ h₂
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [h₁, h₂, RCLike.inner_apply, conj_trivial]
  rw [integral_congr_ae he,
    integral_finsetSum _ fun k _ => integrable_coeFn_mul (degreeStep 5 i k φ) (x k),
    real_inner_comm, selfModeContract, ← self_mode_adjoint hx]
  exact sum_congr rfl fun k _ =>
    (inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm

/-- Each contraction trace extracts the rotation eigenvalue of its projected test field. -/
theorem self_pair_symmetric {i : ℕ} {B : 𝔽 → 𝔽} {x r : Fin 6 → 𝓛}
    (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ) (hx : ∀ k, x k ∈ sphericalHarmonic 5 i)
    (hr : ∀ k, r k ∈ sphericalHarmonic 5 i)
    (hX : ∀ k, ⇑(x k) =ᵐ[σ] fun η => B η k)
    (hR : ∀ k, ⇑(r k) =ᵐ[σ] fun η => currentOperator B η k)
    {φ : 𝓛} {ρ : ℝ}
    (he : ∃ C : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt C) {0}ᶜ ∧
      (∀ k, ⇑(degreeStep 5 i k φ) =ᵐ[σ] fun η => C η k) ∧
      ∀ η : 𝕋, currentOperator C η = ρ • C η) :
    ⟪selfModeContract r, φ⟫ = ρ * ⟪selfModeContract x, φ⟫ := by
  obtain ⟨C, hC, hc, hρ⟩ := he
  rw [← pair_dot hr hR hc, ← self_mode_symmetric hB hC, ← pair_dot hx hX hc,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  change ⟪B η, currentOperator C η⟫ = ρ * ⟪B η, C η⟫
  rw [hρ η, real_inner_smul_right]

end HarmonicMap
