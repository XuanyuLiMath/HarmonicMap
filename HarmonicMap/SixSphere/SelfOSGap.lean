module

public import HarmonicMap.SixSphere.SelfGapCenters
import HarmonicMap.SixSphere.SelfGapTwin
import HarmonicMap.SixSphere.SelfGapLift
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The symmetric remainder after projection onto height over radius

III.5F.4 of `main.tex`. Use the first weight of (2D.2) from III.2D.1
and write the projection with the normalized vector twice height over radius.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem os_projection {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) (w d : ℝ) :
    let s := 1 - t ^ 2
    let r := Real.sqrt s
    s ^ 2 * (t * w - d * (t / r)) ^ 2 = t ^ 2 * s ^ 1 * (r * w - d) ^ 2 := by
  intro s r
  have hp : 0 < s := by
    unfold s
    linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
  have hr : 0 < r := Real.sqrt_pos.2 hp
  rw [show s = r ^ 2 from (Real.sq_sqrt hp.le).symm]
  field_simp

/-- Four times the mass orthogonal to twice height over radius is paid by the shifted derivative. -/
theorem self_os_gap (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let e := fun t => 2 * (t / r t)
    let b := ∫ t, e t * f t ∂ν
    let K := fun t => D t - 1 / t * f t
    Integrable (fun t => K t ^ 2) ν ∧
      4 * (∫ t, (f t - b * e t) ^ 2 ∂ν) ≤ ∫ t, K t ^ 2 ∂ν := by
  intro ν r e b K
  let q := dslope f 0
  let d := 4 * (∫ t, t / r t * f t ∂ν)
  obtain ⟨cq, crq, _, erq, hder⟩ := self_gap_quotient hf hD he hd
  obtain ⟨_, hR, _, eR⟩ := self_gap_quotient_energy 1 hf hD hd
  obtain ⟨_, hR', _, _⟩ := self_gap_quotient_energy 2 hf hD hd
  obtain ⟨h₀, h₁⟩ := self_gap_twin_first crq erq hR hR'
    (fun t ht h => (hder t ht h).2) d (self_gap_centers a ha hf hD he hd).1
  have hz : f 0 = 0 := by
    have h := he 0 (by norm_num)
    rw [neg_zero] at h
    linarith only [h]
  have hK : (fun t => (D t - q t) ^ 2) =ᵐ[ν] fun t => K t ^ 2 := by
    filter_upwards [self_pair_ae a ha] with t ht
    unfold K q
    rw [dslope_of_ne f ht, slope_def_module, hz, sub_zero, sub_zero, smul_eq_mul, one_div]
  have hi : Integrable (fun t => (D t - q t) ^ 2) ν :=
    self_pair_integrable a ha ((hD.sub cq).pow 2)
  refine ⟨hi.congr hK, ?_⟩
  rw [← integral_congr_ae hK]
  have hb (t : ℝ) : b * e t = d * (t / r t) := by
    unfold b e d
    simp_rw [mul_assoc (2 : ℝ), integral_const_mul]
    ring
  simp_rw [hb, ← integral_const_mul]
  have h := self_gap_affine a ha 1 (F := fun t => r t * q t - d)
    (f := fun t => f t - d * (t / r t)) (g := fun t => D t - q t)
    (b := 4) (c := 0) (d := 1) (e := 0)
    (crq.sub continuousOn_const) hR (fun t ht => by
      have hq : t * q t = f t := by
        simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hz t
      rw [← hq]
      exact os_projection ht (q t) d)
    (fun t ht => (eR t (Ioo_subset_Icc_self ht)).symm)
    (by norm_num) le_rfl (by norm_num) (by norm_num) h₀ h₁
  simpa only [zero_mul, add_zero, one_mul] using h

end HarmonicMap
