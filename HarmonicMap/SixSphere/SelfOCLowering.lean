module

public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.SixSphere.SelfOCAdjoint
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The lowering mass of an angular quadratic

III.5D.3 and III.5E.1 of `main.tex`. Testing the isometry on a linear
form moves the degree-two step onto the quadratic field. The linear
moment formula then identifies the norm of the adjoint coordinate.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => Metric.sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓔" => PiLp 2 (fun _ : Fin 6 => (sphericalHarmonic 5 2 : Type))

variable {L : 𝔽 →ₗᵢ[ℝ] 𝓔}

private theorem oc_lowering_step {v : 𝔽} (k : Fin 6) {φ ψ F : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 1) (hψ : ψ ∈ sphericalHarmonic 5 2)
    (he : ⇑φ =ᵐ[σ] fun η => ⟪(η : 𝔽), v⟫)
    (hf : ⇑F =ᵐ[σ] fun η => (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) k - v k) / Real.sqrt 5) :
    ⟪F, ψ⟫ = 6 / Real.sqrt 5 * ⟪φ, degreeStep 5 1 k ψ⟫ := by
  have hc : F = (6 / Real.sqrt 5) • degreeStep 5 2 k φ := by
    apply Lp.ext
    filter_upwards [hf, Lp.coeFn_smul (6 / Real.sqrt 5) (degreeStep 5 2 k φ),
      self_mode_linear_step he k] with η h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, h₃]
    ring
  rw [hc, real_inner_smul_left, inner_degreeStep_left k φ hψ,
    real_inner_comm (degreeStep 5 1 k ψ) φ, inner_degreeStep_left k ψ hφ,
    ← sphereMul_symm, real_inner_comm]

private theorem oc_lowering_inner
    (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5)
    (P : 𝓔) (v : 𝔽) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 1)
    (he : ⇑φ =ᵐ[σ] fun η => ⟪(η : 𝔽), v⟫) :
    ⟪L v, P⟫ = 6 / Real.sqrt 5 * ⟪φ, ∑ k, degreeStep 5 1 k (↑(P k) : 𝓛)⟫ := by
  rw [PiLp.inner_apply, inner_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => oc_lowering_step k hφ (P k).property he (hl v k)

private theorem oc_lowering_norm {a : 𝔽} {q : 𝓛} (hq : q ∈ sphericalHarmonic 5 1)
    (ht : ∀ v : 𝔽, ∀ φ ∈ sphericalHarmonic 5 1, (⇑φ =ᵐ[σ] fun η => ⟪(η : 𝔽), v⟫) →
      ⟪v, a⟫ = 6 / Real.sqrt 5 * ⟪φ, q⟫) :
    ‖a‖ ^ 2 = ‖(selfModeV 2)⁻¹ • q‖ ^ 2 := by
  obtain ⟨w, hw, hn⟩ := self_mode_linear hq
  have had : a = (Real.sqrt 5)⁻¹ • w := by
    refine ext_inner_left ℝ fun v => ?_
    obtain ⟨φ, hφ, he, -⟩ := exists_linear_mem (d := 5) v
    rw [ht v φ hφ he, real_inner_smul_right, inner_eq_integral_of_aeeq _ _ he hw,
      sphere_inner_moment, Nat.cast_ofNat]
    ring
  have hv : selfModeV 2 ^ 2 = 5 / 6 := by
    unfold selfModeV
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  rw [had]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), hv, hn]
  ring

/-- The adjoint coordinate in (OC2) has exactly the normalized lowering mass in (OC3). -/
theorem self_oc_lowering
    (hl : ∀ (v : 𝔽) i, ⇑(↑(L v i) : 𝓛) =ᵐ[σ] fun η : 𝕋 =>
      (6 * ⟪(η : 𝔽), v⟫ * (η : 𝔽) i - v i) / Real.sqrt 5)
    (P : 𝓔) :
    let b := fun k => (↑(P k) : 𝓛)
    ‖L.toContinuousLinearMap.adjoint P‖ ^ 2 =
      ‖(selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (b k))‖ ^ 2 := by
  intro b
  refine oc_lowering_norm (Submodule.sum_mem _ fun k _ =>
    degreeStep_mem (d := 5) 1 k (b k)) fun v φ hφ he => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
  exact oc_lowering_inner hl P v hφ he

end HarmonicMap
