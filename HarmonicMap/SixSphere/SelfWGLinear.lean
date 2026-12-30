module

public import HarmonicMap.SixSphere.SelfWHSixLift

/-!
# Angular linear tests in the last two interactions

III.4G.1 of `main.tex`, lines 15952–15970. The degree-one angular
test carries the factor 1/√6 in the pairing with the mean mode.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓗" => Lp ℝ 2 σ

/-- Cauchy bounds the degree-one pairing with a scalar mean coefficient. -/
theorem self_wg_linear (J : 𝔽) (E : 𝓗) (e : ℝ) :
    e * ⟪E, harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), J⟫ : ℝ))⟫ ≤
      ‖J‖ / Real.sqrt 6 * |e| * ‖E‖ := by
  let w := harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), J⟫ : ℝ))
  have hw : ‖w‖ = ‖J‖ / Real.sqrt 6 := (self_wh_six_lift J).2.2
  calc
    e * ⟪E, w⟫ ≤ |e * ⟪E, w⟫| := le_abs_self _
    _ ≤ |e| * (‖E‖ * ‖w‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm E w) (abs_nonneg e)
    _ = _ := by rw [hw, mul_comm ‖E‖, ← mul_assoc, mul_comm |e|]

/-- The angular linear test respects linear combinations of its representing vectors. -/
theorem self_wg_linear_add (b v : 𝔽) (c d : ℝ) :
    let W := fun p : 𝔽 => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), p⟫ : ℝ))
    W (c • b + d • v) = c • W b + d • W v := by
  intro W
  have hw (p : 𝔽) : ⇑(W p) =ᵐ[σ] fun η => ⟪(η : 𝔽), p⟫ := (self_wh_six_lift p).2.1
  apply Lp.ext
  filter_upwards [hw (c • b + d • v), Lp.coeFn_add (c • W b) (d • W v),
    Lp.coeFn_smul c (W b), Lp.coeFn_smul d (W v), hw b, hw v] with η h₁ h₂ h₃ h₄ hb hv
  rw [h₁, h₂, Pi.add_apply, h₃, h₄, Pi.smul_apply, Pi.smul_apply, hb, hv,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, smul_eq_mul, smul_eq_mul]

end HarmonicMap
