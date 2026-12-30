module

public import HarmonicMap.Link.ArrayLinear
public import HarmonicMap.SixSphere.SelfTrialGradient
import HarmonicMap.Sphere.Moments
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The constant part of the strong correction

III.2B.1, `main.tex` lines 10934–10942. The unscaled pairing is a
zeroth-order moment. Its term with the weighted height vanishes by parity.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The partial isometry is isometric on any strong direction. -/
theorem self_strong_inner (a c : 𝔼) (hc : ⟪a, c⟫ = (0 : ℝ)) (T : 𝔼 →L[ℝ] 𝔼)
    (hn : ∀ ξ, ‖T ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, a⟫ ^ 2) (ξ : 𝔼) :
    ⟪T c, T ξ⟫ = (⟪ξ, c⟫ : ℝ) := by
  have h := hn (c + ξ)
  rw [map_add, norm_add_sq_real, hn, hn, norm_add_sq_real, inner_add_left,
    real_inner_comm a c, hc, real_inner_comm ξ c] at h
  linarith

/-- Unscaled pairing of the weakly corrected test with the constant rotation. -/
theorem self_strong_constant {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (a b c : 𝔼) (ha : ‖a‖ = 1) (hc : ⟪a, c⟫ = (0 : ℝ))
    (T : 𝔼 →L[ℝ] 𝔼) (hn : ∀ ξ, ‖T ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ⟪ξ, a⟫ ^ 2)
    (ho : ∀ ξ, ⟪T ξ, b⟫ = (0 : ℝ)) (b₀ l d α : ℝ)
    {w : 𝔼 → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, T c⟫ : ℝ)
    let τ := fun ξ => (⟪u ξ, T ξ⟫ : ℝ)
    let X := fun ξ => k ξ • T ξ - w ξ • b + (-d) • u ξ + α • z ξ • b
    let G := fun ξ => -37.5 * d * p ξ + 31.25 * (k ξ * τ ξ + (α * z ξ - w ξ) * y ξ) * p ξ
    Integrable (fun ξ : 𝕊 => G ξ) μ ∧
      reducedBilin (d := 6) 6 (hShift 6) u X (l • T) (fun _ => T c) 0 =
        ∫ ξ : 𝕊, G ξ ∂μ := by
  intro z k y p τ X G
  have hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ := (self_trial_gradient a ha b₀).1
  have hb : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 => b) {0}ᶜ := contDiffOn_const
  have hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ := contDiffOn_homExt_inner_left a
  have hX : ContDiffOn ℝ ∞ (homExt X) {0}ᶜ :=
    (((hk.smul (contDiffOn_homExt_clm T)).sub (hw.smul hb)).add
      (hu.contDiffOn.const_smul (-d))).add ((hz.smul hb).const_smul α)
  let E := fun ξ : 𝔼 => k ξ * ⟪ξ, c⟫
  have hE : (∫ ξ : 𝕊, E ξ ∂μ) = 0 := by
    apply sphere_integral_eq_zero_of_odd (f := E)
    intro ξ
    simp [E, k, z, inner_neg_left]
  have ck := continuous_sphere_restrict hk.continuousOn
  have iE : Integrable (fun ξ : 𝕊 => E ξ) μ := integrable_sphere_of_continuous 6 _
    (ck.mul (continuous_subtype_val.inner continuous_const))
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp : Continuous fun ξ : 𝕊 => p ξ := cu.inner continuous_const
  have cy : Continuous fun ξ : 𝕊 => y ξ := cu.inner continuous_const
  have ct : Continuous fun ξ : 𝕊 => τ ξ := cu.inner (T.continuous.comp continuous_subtype_val)
  have cw := continuous_sphere_restrict hw.continuousOn
  have cz := continuous_sphere_restrict hz.continuousOn
  have iG : Integrable (fun ξ : 𝕊 => G ξ) μ := integrable_sphere_of_continuous 6 _
    ((continuous_const.mul cp).add ((continuous_const.mul ((ck.mul ct).add
      (((continuous_const.mul cz).sub cw).mul cy))).mul cp))
  refine ⟨iG, ?_⟩
  rw [reducedBilin_comm, reducedBilin_const hu hharm _ _ _ hX, show hShift 6 = 6.25 by
    norm_num [hShift], ← integral_const_mul]
  have he : (∫ ξ : 𝕊, G ξ + 6.25 * E ξ ∂μ) = ∫ ξ : 𝕊, G ξ ∂μ := by
    rw [integral_add iG (iE.const_mul _), integral_const_mul, hE, mul_zero, add_zero]
  refine Eq.trans ?_ he
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [X, inner_add_right, inner_sub_right, real_inner_smul_right, ho,
    self_strong_inner a c hc T hn, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.property), real_inner_comm (u ξ) (T c)]
  unfold E G τ y p
  ring

end HarmonicMap
