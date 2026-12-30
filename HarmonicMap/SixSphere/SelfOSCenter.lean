module

public import HarmonicMap.SixSphere.SelfEvenRadius
import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfGapProjection
import HarmonicMap.SixSphere.SelfWHOneGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projection and centering of the odd symmetric mode

III.5F.2 and III.5F.4 of `main.tex`. Squaring the normalized height
over radius gives the weight of the two centered multipliers.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Gram entries for the two odd profiles and the means under the projection weight. -/
theorem self_os_center (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let e := fun t => 2 * (t / r t)
    let z := fun t => t * r t
    MemLp e 2 ν ∧ MemLp z 2 ν ∧ (∫ t, e t ^ 2 ∂ν) = 1 ∧
      (∫ t, e t * z t ∂ν) = 2 / 7 ∧ (∫ t, z t ^ 2 ∂ν) = 2 / 21 ∧
      (∫ t, e t ^ 2 * r t ∂ν) = 15 * Real.pi / 64 ∧
      (∫ t, e t ^ 2 * (t ^ 2 / 4) ∂ν) = 3 / 28 := by
  intro ν r e z
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  obtain ⟨hu, h₂, ht, -⟩ := self_gap_projection a ha (f := id) continuousOn_id
  obtain ⟨mr, mi, hr, hi, -, -, hs⟩ := self_even_radius a ha
  refine ⟨hu.const_mul 2, self_gap_mem a ha (continuous_id.mul cr).continuousOn,
    ?_, ?_, ?_, ?_, ?_⟩
  · change (∫ t, (t / r t) ^ 2 ∂ν) = 1 / 4 at h₂
    unfold e
    simp_rw [mul_pow]
    rw [integral_const_mul, h₂]
    norm_num
  · have he : (fun t => e t * z t) =ᵐ[ν] fun t => 2 * t ^ 2 := by
      filter_upwards [hs] with t h
      have hn : r t ≠ 0 := left_ne_zero_of_mul_eq_one h.2
      unfold e z
      field_simp
    rw [integral_congr_ae he, integral_const_mul, ht]
    ring
  · have he (t : ℝ) : z t = r t * t := mul_comm _ _
    simp_rw [he]
    exact (self_wh_one_gram a ha).2.1
  · have he : (fun t => e t ^ 2 * r t) =ᵐ[ν] fun t => 4 * ((r t)⁻¹ - r t) := by
      filter_upwards [hs] with t h
      have hn : r t ≠ 0 := left_ne_zero_of_mul_eq_one h.2
      have hsq : r t ^ 2 = 1 - t ^ 2 := h.1
      unfold e
      field_simp
      rw [hsq]
      ring
    have ir : Integrable r ν := mr.integrable (by norm_num)
    have ii : Integrable (fun t => (r t)⁻¹) ν := mi.integrable (by norm_num)
    change (∫ t, r t ∂ν) = 75 * Real.pi / 256 at hr
    change (∫ t, (r t)⁻¹ ∂ν) = 6 / 5 * (75 * Real.pi / 256) at hi
    rw [integral_congr_ae he, integral_const_mul, integral_sub ii ir, hi, hr]
    ring
  · refine Eq.trans ?_ ((self_even_moments a ha 2).2.2.trans (by norm_num))
    apply integral_congr_ae
    filter_upwards [hs] with t h
    have hsq : r t ^ 2 = 1 - t ^ 2 := h.1
    unfold e
    rw [mul_pow, div_pow, hsq]
    ring

end HarmonicMap
