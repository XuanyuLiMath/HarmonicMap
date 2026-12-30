module

public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.SixSphere.SelfMomentOneBand
import HarmonicMap.Sphere.ParityParts
import Mathlib.Tactic.Ring

/-!
# The adjacent angular series in (4C.3)

III.4C.2, `main.tex` lines 14708–14716. Multiplication by the
coordinate in direction J pairs neighboring angular degrees.
Symmetry makes the two directions contribute equally to the integral.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The sum of the raising pairings is half the coordinate-weighted angular mass. -/
theorem self_aw_three_series {y : 𝕋 → ℝ} (hy : Continuous y) (J : 𝔽) :
    HasSum (fun n : ℕ => ⟪sphereMul 5 J (harmonicProj 5 n y), harmonicProj 5 (n + 1) y⟫)
      (1 / 2 * ∫ η, ⟪(η : 𝔽), J⟫ * y η ^ 2 ∂σ) := by
  have h := memLp_of_continuous_sphere hy
  let φ := h.toLp y
  have he : ⇑(sphereMul 5 J φ) =ᵐ[σ] fun η => ⟪(η : 𝔽), J⟫ * y η := by
    filter_upwards [coeFn_sphereMul 5 J φ, h.coeFn_toLp] with η h₁ h₂
    exact h₁.trans (congrArg (⟪(η : 𝔽), J⟫ * ·) h₂)
  have hi : (∫ η, ⟪(η : 𝔽), J⟫ * y η ^ 2 ∂σ) = ⟪sphereMul 5 J φ, φ⟫ := by
    rw [inner_eq_integral_of_aeeq _ _ he h.coeFn_toLp]
    simp only [sq, mul_assoc]
  obtain ⟨a, ha, hj⟩ : ∃ a : 𝔽, ‖a‖ = 1 ∧ ‖J‖ • a = J := by
    by_cases hJ : J = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hJ]⟩
    · exact ⟨‖J‖⁻¹ • J, norm_smul_inv_norm hJ, smul_inv_smul₀ (norm_ne_zero_iff.mpr hJ) J⟩
  have hs := self_moment_one_band (sphere_harmonicLadder (d := 5) (e := a) ha)
    hasSum_inner_starProjection φ φ
  have ht := (hs.mul_left (1 / 2 : ℝ)).mul_left ‖J‖
  rw [hi, ← hj]
  simp only [sphereMul_smul, real_inner_smul_left, harmonicProj_of_ae_eq h.coeFn_toLp.symm]
  rw [mul_left_comm (1 / 2 : ℝ) ‖J‖]
  have hm (x z : Lp ℝ 2 σ) : ⟪sphereMul 5 a z, x⟫ = ⟪sphereMul 5 a x, z⟫ := by
    rw [sphereMul_symm, real_inner_comm]
  refine ht.congr_fun fun n => ?_
  let P := fun i => (sphericalHarmonic 5 i).starProjection φ
  change ‖J‖ * ⟪sphereMul 5 a (P n), P (n + 1)⟫ =
    ‖J‖ * (1 / 2 * (⟪sphereMul 5 a (P n), P (n + 1)⟫ + ⟪sphereMul 5 a (P (n + 1)), P n⟫))
  rw [hm (P n) (P (n + 1))]
  ring

end HarmonicMap
