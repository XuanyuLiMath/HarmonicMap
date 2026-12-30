module

public import HarmonicMap.SixSphere.SelfMeanGreen
import HarmonicMap.Calculus.Continuity
import HarmonicMap.Sphere.Green
import Mathlib.Tactic.Ring

/-!
# Mixed entries for target rotations

III.2B.1, `main.tex` lines 10891–10901. Both the ordinary and the
scalar Jacobi terms can be evaluated using the negative Laplacian of
the prescribed field. Taking the second field to be a multiple of
the link gives the entry against a multiple of the projection.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Pair two rotation arrays by applying the shifted operator to the first field. -/
theorem self_mean_bilin {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ)
    {v : 𝔼 → 𝔼} (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ)
    (A : 𝔼 → 𝔼) (hA : ∀ ξ ∈ sphere (0 : 𝔼) 1, -Δ (homExt v) ξ = A ξ)
    {g : 𝔼 → 𝔼} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    reducedBilin (d := 6) 6 h u v 0 g 0 =
      ∫ ξ : 𝕊, ⟪A ξ + h • v ξ, g ξ⟫ + 5 * ⟪u ξ, g ξ⟫ *
        (⟪u ξ, A ξ⟫ + h * ⟪u ξ, v ξ⟫ - 2 * gradInner (homExt u) (homExt v) ξ) ∂μ := by
  have hq : ContDiffOn ℝ ∞ (homExt fun x => (⟪u x, g x⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ hg
  have hz : ∀ (w : 𝔼 → 𝔼) (x : 𝔼), currentPairing (d := 6) u w 0 x = 0 := by
    intros
    simp [currentPairing]
  rw [reducedBilin_eq hu hharm 6 h hv hg 0 0, self_mean_green hu hharm h hv A hA hq]
  simp only [hz, integral_zero, add_zero, mul_zero, map_zero, zero_apply,
    show ∀ x, conformalField u 0 x = 0 from fun x => map_zero (fderiv ℝ (homExt u) x),
    inner_zero_left, Finset.sum_const_zero, show (6 : ℝ) - 1 = 5 by norm_num]
  have ig := integrable_sphere_of_continuousOn 6 _
    (continuousOn_gradInner hv hg isOpen_compl_singleton)
  have iv := (integrable_inner_field hv hg).const_mul h
  have cΔ : Continuous fun ξ : 𝕊 => Δ (homExt v) ξ :=
    (continuousOn_laplacian_of_contDiffOn hv isOpen_compl_singleton).comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have cA : Continuous fun ξ : 𝕊 => A ξ :=
    cΔ.neg.congr fun ξ => hA ξ ξ.2
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cv := continuous_sphere_restrict hv.continuousOn
  have cg := continuous_sphere_restrict hg.continuousOn
  have cd : Continuous fun ξ : 𝕊 => gradInner (homExt u) (homExt v) ξ :=
    (continuousOn_gradInner hu.contDiffOn hv isOpen_compl_singleton).comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have iΔ := integrable_sphere_of_continuous 6 _ (cΔ.inner (𝕜 := ℝ) cg)
  have iq : Integrable (fun ξ : 𝕊 => ⟪u ξ, g ξ⟫ *
      (⟪u ξ, A ξ⟫ + h * ⟪u ξ, v ξ⟫ - 2 * gradInner (homExt u) (homExt v) ξ)) μ :=
    integrable_sphere_of_continuous 6 _ ((cu.inner cg).mul
      (((cu.inner cA).add (continuous_const.mul (cu.inner cv))).sub (continuous_const.mul cd)))
  rw [integral_add ig iv, sphere_green_identity 6 v g hv hg, ← integral_neg,
    ← integral_const_mul 5]
  have ineg : Integrable (fun ξ : 𝕊 => -⟪Δ (homExt v) ξ, g ξ⟫) μ := iΔ.neg
  rw [← integral_add ineg iv]
  refine (integral_add (ineg.add iv) (iq.const_mul 5)).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply, inner_add_left, real_inner_smul_left, ← hA ξ ξ.2, inner_neg_left]
  ring

/-- The mixed entry with a scalar multiple of the tangential projection. -/
theorem self_mean_bilin_projection {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ)
    {v : 𝔼 → 𝔼} (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ)
    (A : 𝔼 → 𝔼) (hA : ∀ ξ ∈ sphere (0 : 𝔼) 1, -Δ (homExt v) ξ = A ξ)
    {f : 𝔼 → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) :
    reducedBilin (d := 6) 6 h u v 0 (fun ξ => f ξ • u ξ) 0 =
      ∫ ξ : 𝕊, f ξ * (6 * (⟪u ξ, A ξ⟫ + h * ⟪u ξ, v ξ⟫) -
        10 * gradInner (homExt u) (homExt v) ξ) ∂μ := by
  have hg : ContDiffOn ℝ ∞ (homExt fun ξ => f ξ • u ξ) {0}ᶜ := hf.smul hu.contDiffOn
  rw [self_mean_bilin hu hharm h hv A hA hg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow, inner_add_left,
    real_inner_smul_left, real_inner_comm (A ξ) (u ξ), real_inner_comm (v ξ) (u ξ)]
  ring

end HarmonicMap
