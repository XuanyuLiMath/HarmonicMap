module

public import HarmonicMap.SixSphere.SelfGapCenters
import HarmonicMap.SixSphere.SelfGapTwin
import HarmonicMap.SixSphere.SelfGapLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two height gaps for the odd angular-one coefficients

III.5E.2 of `main.tex`, after (OC6). Both weights in (Ax) use the
projection off height for the original signed height law.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The unweighted and squared-radius gaps with a common linear projection. -/
theorem self_oh_ax (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let c := 7 * (∫ t, t * f t ∂ν)
    let R := fun t => f t - c * t
    let K := fun t => D t - s t * dslope f 0 t
    8 * (∫ t, R t ^ 2 ∂ν) ≤ (∫ t, K t ^ 2 ∂ν) ∧
      72 / 7 * (∫ t, s t * R t ^ 2 ∂ν) ≤ ∫ t, s t * K t ^ 2 ∂ν := by
  intro ν s c R K
  let q := dslope f 0
  obtain ⟨cq, _, eq, _, hder⟩ := self_gap_quotient hf hD he hd
  obtain ⟨hQ, _, eQ, _⟩ := self_gap_quotient_energy 2 hf hD hd
  obtain ⟨hQ', _⟩ := self_gap_quotient_energy 3 hf hD hd
  obtain ⟨h₀, h₁⟩ := self_gap_twin_second cq eq hQ hQ'
    (fun t ht h => (hder t ht h).1) c (self_gap_centers a ha hf hD he hd).2
  have hz : f 0 = 0 := by
    have h := he 0 (by norm_num)
    rw [neg_zero] at h
    linarith only [h]
  have hR (t : ℝ) (_ : t ∈ Ioo (-1 : ℝ) 1) :
      s t ^ 2 * R t ^ 2 = t ^ 2 * s t ^ 2 * (q t - c) ^ 2 := by
    have hq : t * q t = f t := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hz t
    unfold R
    rw [← hq]
    ring
  have hK (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      s t ^ 2 * K t ^ 2 = t ^ 2 * s t ^ 2 * (K t / t) ^ 2 :=
    (eQ t (Ioo_subset_Icc_self ht)).symm
  constructor
  · have h := self_gap_affine a ha 2 (F := fun t => q t - c) (f := R) (g := K)
      (b := 8) (c := 0) (d := 1) (e := 0) (cq.sub continuousOn_const) hQ hR hK
      (by norm_num) le_rfl (by norm_num) (by norm_num) h₀ h₁
    simpa only [zero_mul, add_zero, one_mul, integral_const_mul] using h
  · have h := self_gap_affine a ha 2 (F := fun t => q t - c) (f := R) (g := K)
      (b := 0) (c := 72 / 7) (d := 0) (e := 1) (cq.sub continuousOn_const) hQ hR hK
      le_rfl (by norm_num) (by norm_num) (by norm_num) h₀ h₁
    simpa only [zero_add, one_mul, mul_assoc, integral_const_mul] using h

end HarmonicMap
