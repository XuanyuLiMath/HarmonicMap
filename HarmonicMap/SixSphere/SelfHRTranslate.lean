module

public import HarmonicMap.SixSphere.SelfAKPair
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Shifting the constant matrix inside a radial coefficient

III.3B.3 and III.6A.1 of `main.tex`. For the first angular mode
the coefficient changes by the radial mean times a fixed matrix.
-/

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Decompose a normalized matrix coefficient into its centered and constant parts. -/
theorem self_hr_translate (a : 𝔼) (ha : ‖a‖ = 1)
    {A : ℝ → 𝕄} (hc : ContinuousOn A (Icc (-1) 1)) (D : 𝕄)
    {h : ℝ → ℝ} (hh : Continuous h) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let C := fun (Y : ℝ → 𝕄) => Matrix.of (fun i j => ∫ z, h z * Y z i j ∂ν)
    C A = C (fun t => A t - D) + (∫ z, h z ∂ν) • D := by
  intro ν C
  ext i j
  let e : 𝕄 →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ce : ContinuousOn (fun t => A t i j) (Icc (-1) 1) :=
    e.toContinuousLinearMap.continuous.comp_continuousOn hc
  have im : Integrable (fun t => h t * A t i j) ν :=
    self_pair_integrable a ha (hh.continuousOn.mul ce)
  have ih : Integrable h ν := self_pair_integrable a ha hh.continuousOn
  change (∫ z, h z * A z i j ∂ν) =
    (∫ z, h z * (A z i j - D i j) ∂ν) + (∫ z, h z ∂ν) * D i j
  simp_rw [mul_sub]
  rw [integral_sub im (ih.mul_const _), integral_mul_const, sub_add_cancel]

end HarmonicMap
