module

public import HarmonicMap.SixSphere.SelfSignedLaw
public import HarmonicMap.SixSphere.SelfAngularRecurrence
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial powers on the six-sphere

III.2A.1, `main.tex` lines 10425–10445. The height density contributes
two powers of the squared radius. The two poles have zero height measure,
so the power identity is needed only on the open interval.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem angular_power_density (j : ℝ) :
    (fun z : ℝ => (1 - z ^ 2) ^ 2 * (Real.sqrt (1 - z ^ 2)) ^ j)
      =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)] fun z => (1 - z ^ 2) ^ (j / 2 + 2) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have hp : 0 < 1 - z ^ 2 := by
    linarith only [mul_pos (sub_pos.mpr hz.2) (sub_pos.mpr hz.1)]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp.le, ← Real.rpow_two (1 - z ^ 2),
    ← Real.rpow_add hp, show 2 + 1 / 2 * j = j / 2 + 2 by ring]

/-- Integrability and the two-step radial moment recurrence for a unit axis. -/
theorem self_angular_powers (a : 𝔼) (ha : ‖a‖ = 1) {j : ℝ} (hj : -6 < j) :
    let r := fun ξ : 𝕊 => Real.sqrt (1 - ⟪(ξ : 𝔼), a⟫ ^ 2)
    Integrable (fun ξ => r ξ ^ j) μ ∧
      (∫ ξ, r ξ ^ (j + 2) ∂μ) = (6 + j) / (7 + j) * ∫ ξ, r ξ ^ j ∂μ := by
  intro r
  let g := fun (k z : ℝ) => Real.sqrt (1 - z ^ 2) ^ k
  obtain ⟨hi, he⟩ := self_angular_recurrence hj
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  constructor
  · have hm : Measurable fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ) :=
      (continuous_subtype_val.inner continuous_const).measurable
    refine Integrable.comp_measurable (g := g j) ?_ hm
    have hc : Continuous fun z : ℝ => (15 / 16 : ℝ) * (1 - z ^ 2) ^ 2 :=
      continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow 2)
    rw [self_signed_law a ha, integrable_withDensity_iff_integrable_smul'
      hc.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hi' : Integrable (fun z : ℝ => (1 - z ^ 2) ^ (j / 2 + 2))
        (volume.restrict (Ioc (-1 : ℝ) 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hi
    refine (hi'.const_mul (15 / 16 : ℝ)).congr ?_
    filter_upwards [angular_power_density j] with z hz
    rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity), mul_assoc, ← hz]
  · have hm (k : ℝ) : (∫ ξ, r ξ ^ k ∂μ) =
        15 / 16 * ∫ z in (-1 : ℝ)..1, (1 - z ^ 2) ^ (k / 2 + 2) := by
      have hc : Continuous fun z : ℝ => Real.sqrt (1 - z ^ 2) :=
        (continuous_const.sub (continuous_id.pow 2)).sqrt
      change (∫ ξ, g k ⟪(ξ : 𝔼), a⟫ ∂μ) = _
      rw [self_signed_height_measurable a ha (g k) (hc.measurable.pow_const k),
        intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
        integral_congr_ae (angular_power_density k)]
    rw [hm, hm, show (j + 2) / 2 + 2 = j / 2 + 3 by ring, he, mul_left_comm]

end HarmonicMap
