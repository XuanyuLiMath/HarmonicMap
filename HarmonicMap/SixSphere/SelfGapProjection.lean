module

public import HarmonicMap.SixSphere.SelfGapRadius
import HarmonicMap.SixSphere.SelfGapMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projections of the odd radial profile

III.2D.1, `main.tex` lines 11590–11615. The signed height density
cancels the singular factor in the square of height over radius.
Its second moment and that of height give the two projection constants.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gap_projection_zero {ν : Measure ℝ} {f p : ℝ → ℝ}
    (hf : MemLp f 2 ν) (hp : MemLp p 2 ν) (k : ℝ) (hk : k * (∫ t, p t ^ 2 ∂ν) = 1) :
    let c := k * ∫ t, p t * f t ∂ν
    (∫ t, p t * (f t - c * p t) ∂ν) = 0 := by
  intro c
  have hi : Integrable (fun t => p t * f t) ν := hp.integrable_mul hf
  have hj : Integrable (fun t => p t ^ 2) ν :=
    (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).1 hp
  have he (t : ℝ) : p t * (f t - c * p t) = p t * f t - c * p t ^ 2 := by ring
  simp_rw [he]
  rw [integral_sub hi (hj.const_mul c), integral_const_mul]
  unfold c
  rw [mul_right_comm k, hk, one_mul, sub_self]

/-- The remainders in (2D.2) and (Ax) are orthogonal respectively to
height over radius and to height in the signed height law. -/
theorem self_gap_projection (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let u := fun t : ℝ => t / Real.sqrt (1 - t ^ 2)
    let d := 4 * ∫ t, u t * f t ∂ν
    let c := 7 * ∫ t, t * f t ∂ν
    MemLp u 2 ν ∧ (∫ t, u t ^ 2 ∂ν) = 1 / 4 ∧ (∫ t, t ^ 2 ∂ν) = 1 / 7 ∧
      (∫ t, u t * (f t - d * u t) ∂ν) = 0 ∧ (∫ t, t * (f t - c * t) ∂ν) = 0 := by
  intro ν u d c
  have hu : (∫ t, u t ^ 2 ∂ν) = 1 / 4 := by
    unfold ν
    rw [self_signed_law a ha, self_signed_density]
    have he : (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ 2 * u t ^ 2) =
        ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ 1 := by
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      rw [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      have hs : 0 < 1 - t ^ 2 := by
        linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
      dsimp only [u]
      rw [div_pow, Real.sq_sqrt hs.le, pow_one]
      field_simp
    have h₁ : (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ 1) = 4 / 15 :=
      self_gap_moments.2.1
    rw [he, h₁]
    norm_num
  have ht : (∫ t, t ^ 2 ∂ν) = 1 / 7 := by
    unfold ν
    rw [self_signed_law a ha, self_signed_density]
    simp_rw [mul_comm (((1 : ℝ) - _ ^ 2) ^ 2)]
    have h₂ : (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ 2) = 16 / 105 :=
      self_gap_moments.2.2.1
    rw [h₂]
    norm_num
  have hm : Measurable u :=
    measurable_id.div (continuous_const.sub (continuous_id.pow 2)).sqrt.measurable
  have hU : MemLp u 2 ν := by
    apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    by_contra hn
    rw [integral_undef hn] at hu
    norm_num at hu
  have hF := self_gap_mem a ha hf
  have hT : MemLp (fun t : ℝ => t) 2 ν := self_gap_mem a ha continuousOn_id
  exact ⟨hU, hu, ht, gap_projection_zero hF hU 4 (by rw [hu]; norm_num),
    gap_projection_zero hF hT 7 (by rw [ht]; norm_num)⟩

end HarmonicMap
