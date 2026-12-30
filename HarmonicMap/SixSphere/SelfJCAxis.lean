module

public import HarmonicMap.Defs.SixSphereExterior
import HarmonicMap.SixSphere.SelfAxisUpper
import HarmonicMap.SixSphere.SelfAxisLinear
import HarmonicMap.SixSphere.SelfAxisCubic
import HarmonicMap.SixSphere.SelfJCGap
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.Link.Stress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two axis estimates for the cost of the strong correction

III.2B.2, `main.tex` lines 10989–11021. Apply the weighted estimate to
the two odd degrees of the coordinate product. The stress identity gives
the energy bound, which extends by homogeneity to every source vector.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem jc_axis_unit {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {c : 𝔼} (hc : ‖c‖ = 1) :
    let n := 1 - firstHarmonicMass u
    let D := min (5.44 * n) (3.8 * n + 4.2 * ‖sphereAverage u‖ ^ 2)
    (∫ ξ : 𝕊, ‖conformalField u c ξ‖ ^ 2 ∂μ) ≤
      1 / 7 + (linkEnergy u - 6) / 2 + 5 * ‖firstHarmonic u c‖ ^ 2 / 7 + D := by
  intro n D
  let g := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ) • evenPart u ξ
  obtain ⟨hs, -, h₀, h₁, hn⟩ := degreeMass_sums hu
  have hm : ‖sphereAverage u‖ ^ 2 + degreeMass u 2 + degreeMass u 4 ≤ n := by
    have he := sum_le_hasSum (Finset.range 5) (fun j _ => hn j) hs
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h₀, h₁] at he
    unfold n
    linarith only [he, hn 3]
  obtain ⟨hL, hI⟩ := self_axis_linear hu hc
  have hgap := self_jc_gap_weighted (I₃ := degreeMass g 3) (sq_nonneg _) (hn 2) (hn 4) hm
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hL (fun _ hδ hδ' => self_axis_cubic hu hc hδ hδ')
  have ha := self_axis_upper_unit hu hharm hc
  dsimp only at ha
  unfold D
  linarith only [ha, hI, hgap]

/-- The energy and conformal bounds (2B.1) hold in arbitrary directions.
Only the second requires a unit direction. -/
theorem self_jc_axis {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (c : 𝔼) :
    let n := 1 - firstHarmonicMass u
    let D := min (5.44 * n) (3.8 * n + 4.2 * ‖sphereAverage u‖ ^ 2)
    (8 * ‖c‖ ^ 2 - 2 * ‖firstHarmonic u c‖ ^ 2) / 7 - (2 / 5) * D * ‖c‖ ^ 2 ≤
      (∫ ξ : 𝕊, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), c⟫ ^ 2 ∂μ) ∧
      (‖c‖ = 1 → (∫ ξ : 𝕊, ‖conformalField u c ξ‖ ^ 2 ∂μ) ≤
        1 / 7 + (linkEnergy u - 6) / 2 + 5 * ‖firstHarmonic u c‖ ^ 2 / 7 + D) := by
  intro n D
  refine ⟨?_, fun hc => jc_axis_unit hu hharm hc⟩
  by_cases hc : c = 0
  · simp [hc]
  let b := ‖c‖⁻¹ • c
  have hb : ‖b‖ = 1 := norm_smul_inv_norm hc
  have he : ‖c‖ • b = c := by
    unfold b
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_smul]
  have ht : (8 - 2 * ‖firstHarmonic u b‖ ^ 2) / 7 - (2 / 5) * D ≤
      ∫ ξ : 𝕊, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), b⟫ ^ 2 ∂μ := by
    have h₁ := conformalField_stress hu hharm b
    rw [hb, one_pow, one_mul] at h₁
    norm_num at h₁
    have h₂ := jc_axis_unit hu hharm hb
    dsimp only at h₂
    unfold linkEnergy at h₂
    unfold D n
    linarith only [h₁, h₂]
  have hA : ‖firstHarmonic u c‖ ^ 2 = ‖c‖ ^ 2 * ‖firstHarmonic u b‖ ^ 2 := by
    conv_lhs => rw [← he]
    rw [map_smul, norm_smul, norm_norm, mul_pow]
  have hE : (∫ ξ : 𝕊, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), c⟫ ^ 2 ∂μ) =
      ‖c‖ ^ 2 * ∫ ξ : 𝕊, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼), b⟫ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hξ : ⟪(ξ : 𝔼), c⟫ = ‖c‖ * ⟪(ξ : 𝔼), b⟫ := by
      rw [← real_inner_smul_right, he]
    simp only [hξ]
    ring
  rw [hA, hE]
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg ‖c‖)]

end HarmonicMap
