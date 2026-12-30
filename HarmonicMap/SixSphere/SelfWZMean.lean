module

public import HarmonicMap.SixSphere.SelfWHSixLift
import HarmonicMap.SixSphere.SelfModeParseval
import HarmonicMap.Sphere.SphereMul

/-!
# The zeroth angular pairing in the weak adjacent series

III.4G.4 of `main.tex`. For the first summand of (4C.3), multiplication
by the linear test takes the constant projection to a first harmonic.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The zeroth pairing factors through the angular mean and the first linear moment. -/
theorem self_wz_mean (y : 𝕋 → ℝ) (hy : Continuous y) (J : 𝔽) :
    ⟪sphereMul 5 J (harmonicProj 5 0 y), harmonicProj 5 1 y⟫ =
      (∫ η, y η ∂σ) * ⟪harmonicProj 5 1 y,
        harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), J⟫ : ℝ))⟫ := by
  let m := ∫ η, y η ∂σ
  let w := harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), J⟫ : ℝ))
  have hm : MemLp y 2 σ := hy.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hw : ⇑w =ᵐ[σ] fun η => ⟪(η : 𝔽), J⟫ := (self_wh_six_lift J).2.1
  have h : sphereMul 5 J (harmonicProj 5 0 y) = m • w := by
    apply Lp.ext
    filter_upwards [coeFn_sphereMul 5 J (harmonicProj 5 0 y), self_mode_mean hm,
      Lp.coeFn_smul m w, hw] with η h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, Pi.smul_apply, smul_eq_mul, h₄]
    exact mul_comm _ _
  rw [h, real_inner_smul_left, real_inner_comm w]

end HarmonicMap
