module

public import HarmonicMap.Defs.ComparisonCore
import HarmonicMap.SixSphere.MeanCoupling
import HarmonicMap.SixSphere.MatchedTest
import HarmonicMap.SixSphere.DegreeParity

/-!
# Pairing the diagonal correction with the mean

III.1.13, `main.tex` lines 7682–7698. Apply (PM) with scalar multiplier
zero. The correction has arbitrary trace, whose contribution is retained
in the centered pairing.
-/

open MeasureTheory Metric
open scoped Real RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

private theorem z_odd_pairing (hu : IsSmoothLink 6 6 u) (W : 𝔼 →L[ℝ] 𝔼)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    ∫ ξ, ⟪W ξ, oddPart u ξ⟫ ∂μ = (∑ i, ⟪W (e i), firstHarmonic u (e i)⟫) / 7 := by
  have hz := continuous_sphere_oddPart hu
  have hc (i : Fin 7) : Continuous fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), e i⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hw (ξ : 𝔼) : ⟪W ξ, oddPart u ξ⟫ =
      ∑ i, ⟪ξ, e i⟫ * ⟪W (e i), oddPart u ξ⟫ := by
    have h : W ξ = ∑ i, ⟪e i, ξ⟫ • W (e i) := by
      conv_lhs => rw [← e.sum_repr' ξ]
      simp only [map_sum, map_smul]
    rw [h, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_comm]
  simp only [hw]
  have hiSum (i : Fin 7) : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
      (⟪(ξ : 𝔼), e i⟫ : ℝ) * ⟪W (e i), oddPart u ξ⟫) μ :=
    integrable_sphere_of_continuous 6 _ ((hc i).mul (continuous_const.inner hz))
  rw [integral_finsetSum _ fun i _ => hiSum i, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Integrable (fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), e i⟫ : ℝ) • oddPart u ξ) μ :=
    integrable_sphere_of_continuous 6 _ ((hc i).smul hz)
  rw [← firstHarmonic_oddPart hu, firstHarmonic_apply _ hz, real_inner_smul_right,
    ← integral_inner hi, finrank_euclideanSpace_fin]
  simp only [real_inner_smul_right]
  ring

private theorem z_mean_pairing (hu : IsSmoothLink 6 6 u) (W : 𝔼 →L[ℝ] 𝔼) :
    let v := sphereAverage u
    ((∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ) - (∫ ξ, ⟪W ξ, oddPart u ξ⟫ ∂μ) * ‖v‖ ^ 2) ^ 2 ≤
      ‖v‖ ^ 2 * (∫ ξ, ‖evenPart u ξ - v‖ ^ 2 ∂μ) * ∫ ξ, ‖W ξ‖ ^ 2 ∂μ := by
  intro v
  rcases eq_or_ne v 0 with hv | hv
  · simp [hv]
  have hn := norm_pos_iff.mpr hv
  have cu := continuous_sphere_u hu
  have cz := continuous_sphere_oddPart hu
  have cw : Continuous fun ξ : sphere (0 : 𝔼) 1 => W ξ := W.continuous.comp continuous_subtype_val
  have hpair : ⟪v, ∫ ξ, ⟪W ξ, u ξ⟫ • u ξ ∂μ⟫ = ∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ := by
    have cwu : Continuous fun ξ : sphere (0 : 𝔼) 1 => (⟪W ξ, u ξ⟫ : ℝ) := cw.inner cu
    have hi : Integrable (fun ξ : sphere (0 : 𝔼) 1 => (⟪W ξ, u ξ⟫ : ℝ) • u ξ) μ :=
      integrable_sphere_of_continuous 6 _ (cwu.smul cu)
    rw [← integral_inner hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [real_inner_smul_right, real_inner_comm v, real_inner_comm (W _)]
    ring
  have hpm := productMean_general hu W (e₀ := ‖v‖⁻¹ • v)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']) 0
  have he : ⟪sphereAverage u, ‖v‖⁻¹ • v⟫ ^ 2 = ‖sphereAverage u‖ ^ 2 := by
    change ⟪v, ‖v‖⁻¹ • v⟫ ^ 2 = ‖v‖ ^ 2
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  simp only [zero_smul, sub_zero, zero_mul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_norm, mul_pow, he, ← (evenPart_mean hu).2] at hpm
  have hodd : ∫ ξ, ‖W ξ‖ ^ 2 * ‖oddPart u ξ‖ ^ 2 ∂μ ≤ ∫ ξ, ‖W ξ‖ ^ 2 ∂μ := by
    refine integral_mono (integrable_sphere_of_continuous 6 _ ((cw.norm.pow 2).mul (cz.norm.pow 2)))
      (integrable_sphere_of_continuous 6 _ (cw.norm.pow 2)) fun ξ => ?_
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    linarith only [(normSq_evenPart_add_oddPart hu ξ.2).1, sq_nonneg ‖evenPart u ξ‖]
  have hp : 0 ≤ ∫ ξ, ‖evenPart u ξ - sphereAverage u‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hb := hpm.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans hodd) hp)
  have h := mul_le_mul_of_nonneg_left hb (sq_nonneg ‖v‖)
  rw [real_inner_smul_left, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow,
    one_mul, ← mul_assoc, inner_sub_right, hpair, real_inner_smul_right] at h
  unfold v at h
  rw [real_inner_self_eq_norm_sq] at h
  exact h

/-- **III.1.13**, (PM) for the diagonal correction in the direction of the mean. -/
theorem self_z_mean (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (T : TestCoeffs) :
    let W := corrMap u e T
    let s := firstHarmonicMass u
    let v := sphereAverage u
    let S := ∑ i, x i * T.p i
    let T₂ := ∑ i, x i * T.p i ^ 2
    ((∫ ξ, ⟪u ξ, v⟫ * ⟪u ξ, W ξ⟫ ∂μ) - √s * S * ‖v‖ ^ 2 / 7) ^ 2 ≤
      ‖v‖ ^ 2 * (∫ ξ, ‖evenPart u ξ - v‖ ^ 2 ∂μ) * (T₂ / 7) := by
  intro W s v S T₂
  have hV := (normalized_frame hF hs).1
  have hw (i : Fin 7) : W (e i) = T.p i • normalizedHarmonic u (e i) := by
    unfold W
    rw [corrMap, ContinuousLinearMap.comp_apply, sourceDiag_apply_basis, map_smul]
  have hm : ∫ ξ, ⟪W ξ, oddPart u ξ⟫ ∂μ = √s * S / 7 := by
    unfold S
    rw [z_odd_pairing hu W e, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have ha : firstHarmonic u (e i) = √s • normalizedHarmonic u (e i) := by
      unfold s
      rw [normalizedHarmonic, smul_apply, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hs).ne', one_smul]
    rw [hw, ha, real_inner_smul_left, real_inner_smul_right, hV, ite_eq_left rfl]
    ring
  have ht : ∫ ξ, ‖W ξ‖ ^ 2 ∂μ = T₂ / 7 := by
    unfold T₂
    rw [integral_normSq_clm (d := 6) W e]
    norm_num
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq,
      hV, ite_eq_left rfl, mul_comm]
  have h := z_mean_pairing hu W
  dsimp only at h
  rw [hm, ht, div_mul_eq_mul_div] at h
  exact h

end HarmonicMap
