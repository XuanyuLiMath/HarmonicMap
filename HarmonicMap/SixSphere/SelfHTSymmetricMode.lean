module

public import HarmonicMap.SixSphere.SelfHTSkewMode
import HarmonicMap.SixSphere.SelfHTSymmetric
import HarmonicMap.SixSphere.SelfModeProduct

/-!
# Symmetric coupling of the angular modes in (HT)

III.5B.2 of `main.tex`. Integrate the pointwise symmetric estimate
before separating the product and contraction terms.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

/-- The symmetric interaction is bounded by the mean of the two coefficient norms. -/
theorem self_ht_symmetric_mode (J M : 𝔽) (b : Fin 6 → 𝓛) :
    |(1 / 2 : ℝ) * selfModeProduct J b b + ⟪selfModeContract b, selfModeAxis M b⟫| ≤
      (‖J + M‖ + ‖M‖) / 2 * ∑ k, ‖b k‖ ^ 2 := by
  obtain ⟨B, hb, mB, eB⟩ := self_ht_field b
  have i₁ : Integrable (fun η : 𝕋 => ⟪(η : 𝔽), J⟫ * ‖B η‖ ^ 2) σ := by
    refine mB.norm.integrable_sq.bdd_mul (c := ‖J‖)
      (continuous_subtype_val.inner (𝕜 := ℝ) (continuous_const (y := J))).aestronglyMeasurable
      (ae_of_all _ fun η => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) (η : 𝔽) J).trans_eq
      (by rw [mem_sphere_zero_iff_norm.mp η.2, one_mul])
  have i₂ : Integrable (fun η : 𝕋 => ⟪(η : 𝔽), B η⟫ * ⟪B η, M⟫) σ :=
    (self_ht_contract_mem mB).integrable_mul (mB.inner_const (𝕜 := ℝ) M)
  rw [selfModeProduct, ← self_mode_product hb hb J, self_mode_axis_pair hb hb M, ← eB]
  simp_rw [real_inner_self_eq_norm_sq]
  rw [← integral_const_mul, ← integral_add (i₁.const_mul _) i₂, ← Real.norm_eq_abs,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (mB.norm.integrable_sq.const_mul _)
    (ae_of_all _ fun η => ?_)
  rw [Real.norm_eq_abs, ← mul_assoc, real_inner_comm M (B η)]
  exact self_ht_symmetric (η : 𝔽) J M (B η) (mem_sphere_zero_iff_norm.mp η.2)

end HarmonicMap
