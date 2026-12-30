module

public import HarmonicMap.Defs.ArrayPairing
import HarmonicMap.SixSphere.SelfStrongColumnSplit
import HarmonicMap.SixSphere.SelfMeanWeighted
import HarmonicMap.SixSphere.SelfMeanGreen
import HarmonicMap.Calculus.Continuity
import Mathlib.Tactic.Ring

/-!
# Seventh column of a rotation against a multiple of the projection

III.2B.1, `main.tex` lines 10966–10981. Apply the scalar Green identity
to both axial terms. The common height in the remaining vector
pairing supplies the factor `y²` in (XY).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Separate the ordinary scalar entry and the correction weighted by the squared height. -/
theorem self_strong_column {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) (b : 𝔼) (hb : ‖b‖ = 1)
    {v : 𝔼 → 𝔼} (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (ho : ∀ ξ, ⟪v ξ, b⟫ = (0 : ℝ))
    (A : 𝔼 → 𝔼) (hA : ∀ ξ ∈ sphere (0 : 𝔼) 1, -Δ (homExt v) ξ = A ξ)
    {f : 𝔼 → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) :
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let q := fun ξ => (⟪u ξ, v ξ⟫ : ℝ)
    let D := gradInner (homExt u) (homExt v)
    let U := fun ξ => f ξ • u ξ
    shiftedJacobiBilin h u (arrayColumn (d := 6) u v 0 b) (arrayColumn (d := 6) u U 0 b) =
      (∫ ξ : 𝕊, f ξ * (⟪u ξ, A ξ⟫ + h * q ξ - 2 * D ξ) ∂μ) +
        ∫ ξ : 𝕊, y ξ ^ 2 * (2 * f ξ * D ξ + gradInner (homExt v) (homExt U) ξ -
          f ξ * ⟪u ξ, A ξ⟫) ∂μ := by
  intro y q D U
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ := hf.smul hu.contDiffOn
  have hp : ContDiffOn ℝ ∞ (homExt fun x => (⟪u x, U x⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ hU
  have ht : ContDiffOn ℝ ∞ (homExt fun x => (⟪y x • U x, b⟫ : ℝ)) {0}ᶜ :=
    (hy.smul hU).inner ℝ contDiffOn_const
  have hs := self_strong_column_split hu h b hb hv ho hU
  dsimp only at hs
  rw [hs, self_mean_green hu hharm h hv A hA hp, self_mean_weighted hu hharm h b hv hU,
    self_mean_green hu hharm h hv A hA ht]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [U, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow, mul_one, q, D]
  have cy := continuous_sphere_restrict hy.continuousOn
  have cu := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cv := continuous_sphere_restrict hv.continuousOn
  have cU := continuous_sphere_restrict hU.continuousOn
  have ct := continuous_sphere_restrict ht.continuousOn
  have cA : Continuous fun ξ : 𝕊 => A ξ := by
    have cΔ : Continuous fun ξ : 𝕊 => Δ (homExt v) ξ :=
      (continuousOn_laplacian_of_contDiffOn hv isOpen_compl_singleton).comp_continuous
        continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
    exact cΔ.neg.congr fun ξ => hA ξ ξ.2
  have cd {g k : 𝔼 → 𝔼} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
      (hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ) :
      Continuous fun ξ : 𝕊 => gradInner (homExt g) (homExt k) ξ :=
    (continuousOn_gradInner hg hk isOpen_compl_singleton).comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have i₁ : Integrable (fun ξ : 𝕊 => y ξ ^ 2 *
      (gradInner (homExt v) (homExt U) ξ + h * ⟪v ξ, U ξ⟫)) μ :=
    integrable_sphere_of_continuous 6 _
      ((cy.pow 2).mul ((cd hv hU).add (continuous_const.mul (cv.inner cU))))
  have i₂ : Integrable (fun ξ : 𝕊 => ⟪y ξ • U ξ, b⟫ *
      (⟪u ξ, A ξ⟫ + h * q ξ - 2 * D ξ)) μ :=
    integrable_sphere_of_continuous 6 _ (ct.mul (((cu.inner cA).add
      (continuous_const.mul (cu.inner cv))).sub (continuous_const.mul (cd hu.contDiffOn hv))))
  refine (integral_sub i₁ i₂).symm.trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [real_inner_smul_left, U, real_inner_smul_right, real_inner_comm (v ξ) (u ξ),
    y, q]
  ring

end HarmonicMap
