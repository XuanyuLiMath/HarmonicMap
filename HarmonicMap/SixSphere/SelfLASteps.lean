module

public import HarmonicMap.SixSphere.SelfLAProductContract
public import HarmonicMap.SixSphere.SelfLAQuadratic
import Mathlib.Tactic.Ring

/-!
# Projecting the contraction of the degree-two product

III.6A.3 of `main.tex`. Separate the linear correction for the
constant part of the vector product before taking the cubic projection.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem la_contract (M : 𝕄) (a : 𝔽) {φ : 𝓛}
    (hφ : ⇑φ =ᵐ[σ] fun η => ⟪(η : 𝔽), toEuclideanLin M η⟫) :
    selfModeContract (selfLAProduct M a) =
      Real.sqrt 6 • (sphereMul 5 a φ - (1 / 6 : ℝ) • selfLALinear (toEuclideanLin M a)) := by
  let x := selfLALinear (toEuclideanLin M a)
  have hx : ⇑x =ᵐ[σ] fun η => ⟪(η : 𝔽), toEuclideanLin M a⟫ :=
    (self_wh_six_lift _).2.1
  apply Lp.ext
  filter_upwards [self_la_product_contract M a, hφ, hx, coeFn_sphereMul 5 a φ,
    Lp.coeFn_smul (1 / 6 : ℝ) x, Lp.coeFn_sub (sphereMul 5 a φ) ((1 / 6 : ℝ) • x),
    Lp.coeFn_smul (Real.sqrt 6) (sphereMul 5 a φ - (1 / 6 : ℝ) • x)]
    with η h hq hl h₁ h₂ h₃ h₄
  change _ = (Real.sqrt 6 • (sphereMul 5 a φ - (1 / 6 : ℝ) • x) : 𝓛) η
  rw [h, h₄, Pi.smul_apply, smul_eq_mul, h₃, Pi.sub_apply, h₁, hq, h₂, Pi.smul_apply,
    smul_eq_mul, hl]
  ring

private theorem la_contract_proj (M : 𝕄) (a : 𝔽) {φ : 𝓛}
    (hφ : ⇑φ =ᵐ[σ] fun η => ⟪(η : 𝔽), toEuclideanLin M η⟫) (i : ℕ) :
    (∑ k, degreeStep 5 i k (selfLAProduct M a k)) = Real.sqrt 6 •
      (dirStep 5 i a φ - (1 / 6 : ℝ) •
        (sphericalHarmonic 5 i).starProjection (selfLALinear (toEuclideanLin M a))) := by
  have e := congrArg (sphericalHarmonic 5 i).starProjection (la_contract M a hφ)
  simp only [selfModeContract, map_sum, map_smul, map_sub] at e
  exact e

private theorem la_scale (r : ℝ) {p q : 𝓛} (h : p = Real.sqrt 6 • q) :
    r⁻¹ • p = (Real.sqrt 6 / r) • q := by
  rw [h, smul_smul, div_eq_inv_mul]

/-- Project the normal component into degrees three and one. -/
theorem self_la_steps (M : 𝕄) (a : 𝔽) {φ : 𝓛}
    (hφ : ⇑φ =ᵐ[σ] fun η => ⟪(η : 𝔽), toEuclideanLin M η⟫) :
    selfLARaise M a = (Real.sqrt 6 / selfModeU 2) • dirStep 5 3 a φ ∧
    selfLALower M a = (Real.sqrt 6 / selfModeV 2) •
      (dirStep 5 1 a φ - (1 / 6 : ℝ) • selfLALinear (toEuclideanLin M a)) := by
  let x := selfLALinear (toEuclideanLin M a)
  have hx : x ∈ sphericalHarmonic 5 1 := (self_wh_six_lift _).1
  have h₃ : (sphericalHarmonic 5 3).starProjection x = 0 := by
    have ho : x ∈ (sphericalHarmonic 5 3)ᗮ :=
      (Submodule.mem_orthogonal _ _).mpr fun y hy =>
        sphericalHarmonic_orthogonalFamily 5 (by decide : 3 ≠ 1) ⟨y, hy⟩ ⟨x, hx⟩
    exact Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) (by simpa using ho)
  have h₁ : (sphericalHarmonic 5 1).starProjection x = x :=
    Submodule.starProjection_eq_self_iff.mpr hx
  have h := la_contract_proj M a hφ
  constructor
  · have e := h 3
    rw [h₃, smul_zero, sub_zero] at e
    exact la_scale (selfModeU 2) e
  · have e := h 1
    rw [h₁] at e
    exact la_scale (selfModeV 2) e

end HarmonicMap
