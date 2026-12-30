module

public import HarmonicMap.Link.MeanOfHeight
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# Height moments of the weak component

III.2B.1, `main.tex` lines 10908–10917 and 10940–10960. Integrate the axial
derivative of the weak component by parts against a transverse coordinate,
then against its product with the height.
-/

open Metric MeasureTheory
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two transverse moments of the axial derivative used in (AE). -/
theorem self_mean_height {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (a b c : 𝔼)
    (ha : ‖a‖ = 1) (hc : ⟪a, c⟫ = (0 : ℝ)) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let Y := fun ξ => (⟪conformalField u a ξ, b⟫ : ℝ)
    (∫ ξ : 𝕊, f ξ * Y ξ ∂μ) = 7 * (∫ ξ : 𝕊, f ξ * z ξ * y ξ ∂μ) ∧
      (∫ ξ : 𝕊, f ξ * z ξ * Y ξ ∂μ) = ∫ ξ : 𝕊, f ξ * (8 * z ξ ^ 2 - 1) * y ξ ∂μ := by
  intro z f y Y
  have hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ := contDiffOn_homExt_inner_left a
  have hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ := contDiffOn_homExt_inner_left c
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have dy (ξ : 𝕊) : fderiv ℝ (homExt y) ξ a = Y ξ := by
    have h := fderiv_homExt_inner hu.contDiffOn (f := fun _ => b) contDiffOn_const ξ.2 a
    have hb : conformalField (fun _ : 𝔼 => b) a (ξ : 𝔼) = 0 := by
      simp [conformalField, show homExt (fun _ : 𝔼 => b) = fun _ => b from rfl]
    simpa only [hb, inner_zero_right, add_zero] using h
  have parts (p : 𝔼 → ℝ) (hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ) :
      (∫ ξ : 𝕊, p ξ * Y ξ ∂μ) =
        ∫ ξ : 𝕊, (6 * z ξ * p ξ - fderiv ℝ (homExt p) ξ a) * y ξ ∂μ := by
    let g := fun x => p x * y x
    have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := hp.mul hy
    have iD : Integrable (fun ξ : 𝕊 => fderiv ℝ (homExt g) ξ a) μ :=
      integrable_sphere_of_continuousOn 6 _
        ((hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
          continuousOn_const)
    have ip : Integrable (fun ξ : 𝕊 => y ξ * fderiv ℝ (homExt p) ξ a) μ :=
      integrable_sphere_of_continuous 6 _ ((continuous_sphere_restrict hy.continuousOn).mul
        ((contDiffOn_conformalField hp a).continuousOn.comp_continuous continuous_subtype_val
          (fun ξ => ne_zero_of_mem_unit_sphere ξ)))
    have iz : Integrable (fun ξ : 𝕊 => z ξ * g ξ) μ :=
      integrable_sphere_of_continuous 6 _ ((continuous_sphere_restrict hz.continuousOn).mul
        (continuous_sphere_restrict hg.continuousOn))
    have hd : (∫ ξ : 𝕊, fderiv ℝ (homExt g) ξ a ∂μ) = 6 * ∫ ξ : 𝕊, z ξ * g ξ ∂μ := by
      simpa only [Nat.cast_ofNat, z] using sphere_integral_fderiv_homExt_apply hg a
    calc
      _ = (∫ ξ : 𝕊, fderiv ℝ (homExt g) ξ a ∂μ) -
          (∫ ξ : 𝕊, y ξ * fderiv ℝ (homExt p) ξ a ∂μ) := by
        rw [← integral_sub iD ip]
        refine integral_congr_ae (.of_forall fun ξ => ?_)
        beta_reduce
        unfold g
        rw [fderiv_homExt_mul hy hp ξ.2 a, dy, add_sub_cancel_right]
      _ = _ := by
        rw [hd, ← integral_const_mul, ← integral_sub (iz.const_mul _) ip]
        refine integral_congr_ae (.of_forall fun ξ => ?_)
        unfold g
        ring
  have dc (v : 𝔼) (ξ : 𝕊) :
      fderiv ℝ (homExt fun x => (⟪x, v⟫ : ℝ)) ξ a = ⟪a, v⟫ - z ξ * ⟪(ξ : 𝔼), v⟫ := by
    have h := conformalField_clm (innerSL ℝ v) a ξ.2
    simp only [conformalField, innerSL_apply_apply, smul_eq_mul] at h
    rw [show (fun x : 𝔼 => (⟪x, v⟫ : ℝ)) = (fun x => (⟪v, x⟫ : ℝ)) from
      funext fun x => real_inner_comm v x, h, real_inner_comm a v, real_inner_comm (ξ : 𝔼) v]
  constructor
  · rw [parts f hf, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    beta_reduce
    unfold f
    rw [dc c ξ, hc]
    ring
  · have hp : ContDiffOn ℝ ∞ (homExt fun x => f x * z x) {0}ᶜ := hf.mul hz
    rw [parts _ hp]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    beta_reduce
    rw [fderiv_homExt_mul hz hf ξ.2 a]
    unfold f z
    rw [dc a ξ, dc c ξ, hc, real_inner_self_eq_norm_sq, ha]
    unfold z
    ring

end HarmonicMap
