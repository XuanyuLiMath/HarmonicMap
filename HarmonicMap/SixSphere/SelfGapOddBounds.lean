module

public import HarmonicMap.SixSphere.SelfGapCenters
public import HarmonicMap.SixSphere.SelfGapTwin
public import HarmonicMap.SixSphere.SelfGapLift
public import HarmonicMap.SixSphere.SelfGapOddHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# Odd radial estimates for both projections

III.2D.1, `main.tex` lines 11587–11620. The first projection uses height
divided by radius. The second uses height. The divided difference at
zero supplies the continuous representative for both remainders.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


private theorem first_projection {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (w d : ℝ) :
    let s := 1 - t ^ 2
    let r := Real.sqrt s
    s ^ 2 * (t * w - d * (t / r)) ^ 2 = t ^ 2 * s ^ 1 * (r * w - d) ^ 2 := by
  intro s r
  have hp : 0 < s := by unfold s; nlinarith [ht.1, ht.2]
  have hr : 0 < r := Real.sqrt_pos.2 hp
  rw [show s = r ^ 2 from (Real.sq_sqrt hp.le).symm]
  field_simp

/-- The remainders in (2D.2) and (Ax) dominate the two projection errors. -/
theorem self_gap_odd_bounds (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    {B : ℝ} (hb : 6.3536 ≤ B) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let q := dslope f 0
    let d := 4 * (∫ t, t / r t * f t ∂ν)
    let c := 7 * (∫ t, t * f t ∂ν)
    let W := fun t => B + 1.14 * s t
    (∫ t, (25.41 + 6.38 * s t) * (f t - d * (t / r t)) ^ 2 ∂ν) ≤
      (∫ t, W t * (D t - q t) ^ 2 ∂ν) ∧
    (∫ t, (8 * B + 72 * 1.14 / 7 * s t) * (f t - c * t) ^ 2 ∂ν) ≤
      ∫ t, W t * (D t - s t * q t) ^ 2 ∂ν := by
  intro ν s r q d c W
  obtain ⟨cq, crq, eq, erq, hder⟩ := self_gap_quotient hf hD he hd
  obtain ⟨hm, hn⟩ := self_gap_centers a ha hf hD he hd
  have hq (t : ℝ) : t * q t = f t := by
    have h := he 0 (by norm_num)
    rw [neg_zero] at h
    have hz : f 0 = 0 := by linarith only [h]
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hz t
  have hB : 0 ≤ B := by linarith only [hb]
  obtain ⟨_, hR, _, eR⟩ := self_gap_quotient_energy 1 hf hD hd
  obtain ⟨hQ, hR', eQ, _⟩ := self_gap_quotient_energy 2 hf hD hd
  obtain ⟨hQ', _⟩ := self_gap_quotient_energy 3 hf hD hd
  constructor
  · obtain ⟨h₀, h₁⟩ := self_gap_twin_first crq erq hR hR'
      (fun t ht h => (hder t ht h).2) d hm
    refine self_gap_affine a ha 1 (F := fun t => r t * q t - d)
      (f := fun t => f t - d * (t / r t)) (g := fun t => D t - q t)
      (b := 25.41) (c := 6.38) (e := 1.14)
      (crq.sub continuousOn_const) hR ?_ ?_ hB (by norm_num)
      (by linarith only [hb]) (by norm_num) h₀ h₁
    · intro t ht
      rw [← hq t]
      exact first_projection ht (q t) d
    · exact fun t ht => (eR t (Ioo_subset_Icc_self ht)).symm
  · obtain ⟨h₀, h₁⟩ := self_gap_twin_second cq eq hQ hQ'
      (fun t ht h => (hder t ht h).1) c hn
    refine self_gap_affine a ha 2 (F := fun t => q t - c)
      (f := fun t => f t - c * t) (g := fun t => D t - s t * q t)
      (b := 8 * B) (c := 72 * 1.14 / 7) (e := 1.14)
      (cq.sub continuousOn_const) hQ ?_ ?_ hB (by norm_num)
      (le_of_eq (mul_comm _ _)) (by norm_num) h₀ h₁
    · intro t _
      rw [← hq t]
      ring
    · exact fun t ht => (eQ t (Ioo_subset_Icc_self ht)).symm

/-- Both equalities and their projected bounds for the same odd profile. -/
theorem self_gap_odd (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    {B : ℝ} (hb : 6.3536 ≤ B) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let q := dslope f 0
    let d := 4 * (∫ t, t / r t * f t ∂ν)
    let c := 7 * (∫ t, t * f t ∂ν)
    let W := fun t => B + 1.14 * s t
    (∫ t, W t * D t ^ 2 ∂ν) = (∫ t, (5 * B + 7 * 1.14 * s t) * f t ^ 2 ∂ν) +
      (∫ t, W t * (D t - q t) ^ 2 ∂ν) ∧
    (∫ t, (25.41 + 6.38 * s t) * (f t - d * (t / r t)) ^ 2 ∂ν) ≤
      (∫ t, W t * (D t - q t) ^ 2 ∂ν) ∧
    (∫ t, W t * D t ^ 2 ∂ν) = (∫ t, (8 * B * s t + 10 * 1.14 * s t ^ 2) * f t ^ 2 ∂ν) +
      (∫ t, W t * (D t - s t * q t) ^ 2 ∂ν) ∧
    (∫ t, (8 * B * s t + 10 * 1.14 * s t ^ 2) * f t ^ 2 ∂ν) +
      (∫ t, (8 * B + 72 * 1.14 / 7 * s t) * (f t - c * t) ^ 2 ∂ν) ≤
      ∫ t, W t * D t ^ 2 ∂ν := by
  intro ν s r q d c W
  obtain ⟨h₁, h₂⟩ := self_gap_odd_height a ha hf hD he hd B
  obtain ⟨h₃, h₄⟩ := self_gap_odd_bounds a ha hf hD he hd hb
  exact ⟨h₁, h₃, h₂, (add_le_add le_rfl h₄).trans_eq h₂.symm⟩

end HarmonicMap
