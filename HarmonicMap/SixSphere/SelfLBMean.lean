module

public import HarmonicMap.Defs.SelfLAProduct
import HarmonicMap.SixSphere.SelfModeVectorProjection
import HarmonicMap.SixSphere.SelfWHSixLift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The lowering vector in the interaction with the first mode

III.6A.5 of `main.tex`, (EV9). The normalized lowering projection
is the linear harmonic of the mean-corrected radial moment.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The normalized degree-two lowering coordinate in terms of the two angular moments. -/
theorem self_lb_mean (B : 𝔽 → 𝔽) (hB : Continuous fun η : 𝕋 => B η) :
    let y := fun k => harmonicProj 5 2 (fun η : 𝕋 => B η k)
    let C := ∫ η : 𝕋, (⟪(η : 𝔽), B η⟫ : ℝ) • (η : 𝔽) ∂σ
    let F := ∫ η : 𝕋, B η ∂σ
    let Y := (Real.sqrt 5)⁻¹ • ((6 : ℝ) • C - F)
    (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (y k)) = Real.sqrt 6 • selfLALinear Y := by
  intro y C F Y
  have hv : (selfModeV 2)⁻¹ = Real.sqrt 6 / Real.sqrt 5 := by
    rw [show selfModeV 2 = Real.sqrt (5 / 6) by norm_num [selfModeV],
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 5), inv_div]
  have hq : (∑ k, degreeStep 5 1 k (y k)) = Real.sqrt 5 • selfLALinear Y := by
    have he : ⇑(∑ k, degreeStep 5 1 k (y k)) =ᵐ[σ] fun η => ⟪(η : 𝔽), Real.sqrt 5 • Y⟫ :=
      self_mode_vector_q hB
    refine Lp.ext (he.trans ?_)
    have hy : ⇑(selfLALinear Y) =ᵐ[σ] fun η => ⟪(η : 𝔽), Y⟫ := (self_wh_six_lift Y).2.1
    filter_upwards [Lp.coeFn_smul (Real.sqrt 5) (selfLALinear Y), hy] with η h hη
    rw [h, Pi.smul_apply, smul_eq_mul, hη, real_inner_smul_right]
  rw [hq, hv, smul_smul, div_mul_cancel₀ _ (by positivity : Real.sqrt 5 ≠ 0)]

end HarmonicMap
