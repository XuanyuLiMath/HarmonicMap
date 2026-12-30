module

public import HarmonicMap.SixSphere.SelfMeanBilin
import HarmonicMap.SixSphere.SelfMeanDeriv
import HarmonicMap.SixSphere.SelfMeanHeight
import HarmonicMap.SixSphere.SelfTrialAxial
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# Pairings of the transverse projection with the weak fields

III.2B.1, `main.tex` lines 10905–10917 and 10943–10952. The two height
moments eliminate the axial derivative in the weak mean entry and the
last column of the transverse projection.
-/

open Metric MeasureTheory
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weak mean and axial pairings of the projection weighted by a transverse coordinate. -/
theorem self_strong_weak {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b c : 𝔼)
    (ha : ‖a‖ = 1) (hc : ⟪a, c⟫ = (0 : ℝ)) (h K : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let f := fun ξ : 𝔼 => (⟪ξ, c⟫ : ℝ)
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let w := fun ξ => h + (z ξ ^ 2 - 1 / 7) * K
    let Y := fun ξ => w ξ • b
    let U := fun ξ => f ξ • u ξ
    reducedBilin (d := 6) 6 (hShift 6) u Y 0 U 0 =
      (∫ ξ : 𝕊, f ξ * (37.5 * h + (18.5 / 7 - 38.5 * z ξ ^ 2) * K) * y ξ ∂μ) ∧
    shiftedJacobiBilin (hShift 6) u (arrayColumn (d := 6) u U 0 b) (conformalField u a) =
      7 * 2.25 * (∫ ξ : 𝕊, f ξ * z ξ * y ξ ∂μ) := by
  intro z f y w Y U
  let D := fun ξ => (⟪conformalField u a ξ, b⟫ : ℝ)
  have hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ := contDiffOn_homExt_inner_left c
  obtain ⟨h₁, h₂⟩ := self_mean_height hu a b c ha hc
  constructor
  · let A := fun ξ => (14 * (z ξ ^ 2 - 1 / 7) * K) • b
    let M := fun ξ => f ξ * (37.5 * h + (18.5 / 7 - 38.5 * z ξ ^ 2) * K) * y ξ
    let R := fun ξ => f ξ * z ξ * D ξ - f ξ * (8 * z ξ ^ 2 - 1) * y ξ
    obtain ⟨hY, hd⟩ := self_mean_deriv hu a b ha h K
    have hA (ξ : 𝔼) (hξ : ξ ∈ sphere 0 1) : -Δ (homExt Y) ξ = A ξ := (hd ξ hξ).1
    have cf := continuous_sphere_restrict hf.continuousOn
    have cz : Continuous fun ξ : 𝕊 => z ξ := continuous_subtype_val.inner continuous_const
    have cy : Continuous fun ξ : 𝕊 => y ξ :=
      (continuous_sphere_restrict hu.contDiffOn.continuousOn).inner continuous_const
    have cd : Continuous fun ξ : 𝕊 => D ξ :=
      (continuous_sphere_restrict (contDiffOn_homExt_conformalField hu.contDiffOn a).continuousOn
        ).inner continuous_const
    have im : Integrable (fun ξ : 𝕊 => M ξ) μ := integrable_sphere_of_continuous 6 _
      ((cf.mul (continuous_const.add ((continuous_const.sub
        (continuous_const.mul (cz.pow 2))).mul continuous_const))).mul cy)
    have il : Integrable (fun ξ : 𝕊 => f ξ * z ξ * D ξ) μ :=
      integrable_sphere_of_continuous 6 _ ((cf.mul cz).mul cd)
    have ir : Integrable (fun ξ : 𝕊 => f ξ * (8 * z ξ ^ 2 - 1) * y ξ) μ :=
      integrable_sphere_of_continuous 6 _
        ((cf.mul ((continuous_const.mul (cz.pow 2)).sub continuous_const)).mul cy)
    have iR : Integrable (fun ξ : 𝕊 => R ξ) μ := il.sub ir
    have hR : (∫ ξ : 𝕊, R ξ ∂μ) = 0 :=
      (integral_sub il ir).trans (sub_eq_zero.mpr h₂)
    have hpt (ξ : 𝕊) : f ξ * (6 * (⟪u ξ, A ξ⟫ + hShift 6 * ⟪u ξ, Y ξ⟫) -
        10 * gradInner (homExt u) (homExt Y) ξ) = M ξ - 20 * K * R ξ := by
      have hg : gradInner (homExt u) (homExt Y) ξ = 2 * z ξ * K * D ξ := (hd ξ ξ.2).2
      rw [hg]
      simp only [A, Y, w, M, R, y, real_inner_smul_right, hShift, Nat.cast_ofNat]
      ring
    refine (self_mean_bilin_projection hu hharm (hShift 6) (v := Y) hY A hA hf).trans ?_
    rw [integral_congr_ae (.of_forall hpt), integral_sub im (iR.const_mul _),
      integral_const_mul, hR, mul_zero, sub_zero]
  · have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ := hf.smul hu.contDiffOn
    have hn (ξ : 𝕊) : ⟪u ξ, u ξ⟫ = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2),
        one_pow]
    have ht (ξ : 𝕊) : ⟪conformalField u a ξ, u ξ⟫ = (0 : ℝ) :=
      (real_inner_comm _ _).trans (inner_conformalField_eq_zero hu a ξ.2)
    refine (self_trial_axial_pair hu hharm a b hU).trans ?_
    simp only [U, real_inner_smul_right, hn, ht, mul_one, mul_zero, sub_zero]
    have he : (∫ ξ : 𝕊, f ξ * D ξ ∂μ) = 7 * ∫ ξ : 𝕊, f ξ * z ξ * y ξ ∂μ := h₁
    unfold D at he
    rw [he]
    ring

end HarmonicMap
