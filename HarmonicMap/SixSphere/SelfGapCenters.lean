module

public import HarmonicMap.SixSphere.SelfGapQuotient
public import HarmonicMap.SixSphere.SelfSignedLaw
import HarmonicMap.SixSphere.SelfGapMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projection coefficients for the two odd radial gaps

III.2D.1, `main.tex` lines 11587–11620. The coefficients of height over
radius in (2D.2) and of height in (Ax) are the weighted interval means
of the corresponding even quotients.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gap_center_eq (k : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1) 1))
    (c : ℝ) (hc : (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ k) * c =
      ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ k * g t) :
    (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ k * (g t - c)) = 0 := by
  have hw : ContinuousOn (fun t : ℝ => t ^ 2 * (1 - t ^ 2) ^ k) (Icc (-1) 1) :=
    (continuousOn_id.pow 2).mul ((continuousOn_const.sub (continuousOn_id.pow 2)).pow k)
  have le : (-1 : ℝ) ≤ 1 := by norm_num
  have hi : IntervalIntegrable (fun t => t ^ 2 * (1 - t ^ 2) ^ k * g t) volume (-1) 1 :=
    (hw.mul hg).intervalIntegrable_of_Icc le
  have hj : IntervalIntegrable (fun t : ℝ => t ^ 2 * (1 - t ^ 2) ^ k * c) volume (-1) 1 :=
    (hw.mul continuousOn_const).intervalIntegrable_of_Icc le
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_mul_const, hc, sub_self]

/-- Both projection coefficients center their respective even quotients. -/
theorem self_gap_centers (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let q := dslope f 0
    let d := 4 * (∫ t, t / r t * f t ∂ν)
    let c := 7 * (∫ t, t * f t ∂ν)
    (∫ t in (-1 : ℝ)..1, t ^ 2 * s t ^ 1 * (r t * q t - d)) = 0 ∧
      (∫ t in (-1 : ℝ)..1, t ^ 2 * s t ^ 2 * (q t - c)) = 0 := by
  intro ν s r q d c
  obtain ⟨cq, crq, _⟩ := self_gap_quotient hf hD he hd
  obtain ⟨_, h₁, h₂, _⟩ := self_gap_moments
  dsimp only at h₁ h₂
  have hf₀ : f 0 = 0 := by
    have h := he 0 (by norm_num)
    rw [neg_zero] at h
    linarith only [h]
  have hq (t : ℝ) : t * q t = f t := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hf₀ t
  constructor
  · refine gap_center_eq 1 (g := fun t => r t * q t) crq d ?_
    unfold d ν
    rw [h₁, self_signed_law a ha, self_signed_density,
      show ∀ x : ℝ, 4 / 15 * (4 * (15 / 16 * x)) = x by intro x; ring]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hs : 0 ≤ s t := sub_nonneg.mpr ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))
    have hr : 1 - t ^ 2 = r t ^ 2 := (Real.sq_sqrt hs).symm
    have hdiv : (1 - t ^ 2) * (t / r t) = r t * t := by
      rw [hr, ← mul_div_assoc, div_sq_cancel]
    dsimp only
    rw [pow_one, sq (1 - t ^ 2), mul_assoc, ← mul_assoc (1 - t ^ 2) (t / r t),
      hdiv, ← hq t]
    ring
  · refine gap_center_eq 2 (g := q) cq c ?_
    unfold c ν
    rw [h₂, self_signed_law a ha, self_signed_density,
      show ∀ x : ℝ, 16 / 105 * (7 * (15 / 16 * x)) = x by intro x; ring]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← hq t]
    ring

end HarmonicMap
