module

public import HarmonicMap.SixSphere.SelfGapOddHeight
import HarmonicMap.SixSphere.SelfGapCenters
import HarmonicMap.SixSphere.SelfGapTwin
import HarmonicMap.SixSphere.SelfGapLift
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The squared-radius derivative term on the odd average

III.5D.4 of `main.tex`. Apply (Ax) from III.2D.1 with zero constant
weight. Orthogonality to height removes the linear projection.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two potential terms supplied by the 1.14s derivative in (FO3). -/
theorem self_fo_ax (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    (∫ t, t * f t ∂ν) = 0 →
      (∫ t, 1.14 * (10 * s t ^ 2 + 72 * s t / 7) * f t ^ 2 ∂ν) ≤
        ∫ t, 1.14 * s t * D t ^ 2 ∂ν := by
  intro ν s hp
  let q := dslope f 0
  obtain ⟨cq, _, eq, _, hder⟩ := self_gap_quotient hf hD he hd
  obtain ⟨hQ, _, eQ, _⟩ := self_gap_quotient_energy 2 hf hD hd
  obtain ⟨hQ', _⟩ := self_gap_quotient_energy 3 hf hD hd
  have hn := (self_gap_centers a ha hf hD he hd).2
  rw [hp, mul_zero] at hn
  obtain ⟨h₀, h₁⟩ := self_gap_twin_second cq eq hQ hQ' (fun t ht h => (hder t ht h).1) 0 hn
  have hq (t : ℝ) : t * q t = f t := by
    have h := he 0 (by norm_num)
    rw [neg_zero] at h
    have hz : f 0 = 0 := by linarith only [h]
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hz t
  have hg : (∫ t, (0 + 72 * 1.14 / 7 * s t) * f t ^ 2 ∂ν) ≤
      ∫ t, (0 + 1.14 * s t) * (D t - s t * q t) ^ 2 ∂ν := by
    refine self_gap_affine a ha 2 (F := fun t => q t - 0) (f := f)
      (g := fun t => D t - s t * q t) (b := 0) (c := 72 * 1.14 / 7) (d := 0) (e := 1.14)
      (cq.sub continuousOn_const) hQ ?_ ?_ le_rfl (by norm_num)
      (by norm_num) (by norm_num) h₀ h₁
    · intro t _
      rw [← hq t]
      ring
    · exact fun t ht => (eQ t (Ioo_subset_Icc_self ht)).symm
  have hi := (self_gap_odd_height a ha hf hD he hd 0).2
  simp only [mul_zero, zero_mul, zero_add] at hi hg
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have i₁ : Integrable (fun t => 10 * 1.14 * s t ^ 2 * f t ^ 2) ν :=
    self_pair_integrable a ha ((continuousOn_const.mul (cs.pow 2)).mul (hf.pow 2))
  have i₂ : Integrable (fun t => 72 * 1.14 / 7 * s t * f t ^ 2) ν :=
    self_pair_integrable a ha ((continuousOn_const.mul cs).mul (hf.pow 2))
  refine le_trans ?_ ((add_le_add le_rfl hg).trans_eq hi.symm)
  rw [← integral_add i₁ i₂]
  refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_))
  ring

end HarmonicMap
