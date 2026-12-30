module

public import HarmonicMap.Defs.ArrayPairing
import HarmonicMap.Link.ColumnForms
import HarmonicMap.Sphere.GradPairing
import Mathlib.Tactic.Ring

/-!
# Pairing scalar multiples of a target rotation

III.2B.1, `main.tex` lines 10883–10912. For the height `y = ⟪u,b⟫`,
test the harmonic equation with `a c y`. The product rule then removes
all derivatives of the height from the scalar pairing.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem mean_height_product {a c y : 𝔼 → ℝ}
    (ha : ContDiffOn ℝ ∞ (homExt a) {0}ᶜ) (hc : ContDiffOn ℝ ∞ (homExt c) {0}ᶜ)
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    gradInner (homExt fun x => a x * y x) (homExt fun x => c x * y x) ξ =
      y ξ ^ 2 * gradInner (homExt a) (homExt c) ξ +
        gradInner (homExt y) (homExt fun x => a x * c x * y x) ξ := by
  have hr {f g : 𝔼 → ℝ} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
      (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (v : 𝔼 → ℝ) :
      gradInner (homExt v) (homExt fun x => f x * g x) ξ =
        f ξ * gradInner (homExt v) (homExt g) ξ + g ξ * gradInner (homExt v) (homExt f) ξ := by
    rw [gradInner_comm, gradInner_mul_left_sphere hf hg hξ,
      gradInner_comm (homExt g) (homExt v), gradInner_comm (homExt f) (homExt v)]
  have hac : ContDiffOn ℝ ∞ (homExt fun x => a x * c x) {0}ᶜ := ha.mul hc
  rw [gradInner_mul_left_sphere ha hy hξ, hr hc hy y, hr hc hy a, hr hac hy y,
    hr ha hc y, gradInner_comm (homExt a) (homExt y)]
  ring

private theorem mean_scalar {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : 𝔼) {a c : 𝔼 → ℝ}
    (ha : ContDiffOn ℝ ∞ (homExt a) {0}ᶜ) (hc : ContDiffOn ℝ ∞ (homExt c) {0}ᶜ) (h : ℝ) :
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let D := fun ξ : 𝕊 => y ξ ^ 2 * (gradInner (homExt a) (homExt c) ξ + h * a ξ * c ξ)
    Integrable D μ ∧
      scalarJacobiBilin h u (fun ξ => a ξ * y ξ) (fun ξ => c ξ * y ξ) = ∫ ξ, D ξ ∂μ := by
  intro y D
  let ψ := fun ξ => a ξ * c ξ * y ξ
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ := (ha.mul hc).mul hy
  have cy := continuous_sphere_restrict hy.continuousOn
  have ca := continuous_sphere_restrict ha.continuousOn
  have cc := continuous_sphere_restrict hc.continuousOn
  have cg : Continuous (fun ξ : 𝕊 => gradInner (homExt a) (homExt c) ξ) :=
    (continuousOn_gradInner ha hc isOpen_compl_singleton).comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have iD : Integrable D μ := integrable_sphere_of_continuous 6 _
    ((cy.pow 2).mul (cg.add ((continuous_const.mul ca).mul cc)))
  have iψ : Integrable (fun ξ : 𝕊 => gradInner (homExt y) (homExt ψ) ξ +
      (0 - gradNormSq (homExt u) ξ) * (y ξ * ψ ξ)) μ := by
    refine (integrable_shiftedJacobiBilin 0 hu.contDiffOn hy hψ).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm (ψ ξ)]
  have hz : scalarJacobiBilin 0 u y ψ = 0 := by
    unfold y
    rw [scalarJacobiBilin_const hu hharm 0 b hψ, zero_mul]
  refine ⟨iD, ?_⟩
  rw [← add_zero (∫ ξ, D ξ ∂μ), ← hz, scalarJacobiBilin, scalarJacobiBilin, ← integral_add iD iψ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [mean_height_product ha hc hy ξ.2, D, ψ]
  ring

/-- The mean rotation has scalar weight `1 + 5 y²` in the reduced pairing. -/
theorem self_mean_rotation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : 𝔼) (hb : ‖b‖ = 1)
    {a c : 𝔼 → ℝ} (ha : ContDiffOn ℝ ∞ (homExt a) {0}ᶜ)
    (hc : ContDiffOn ℝ ∞ (homExt c) {0}ᶜ) (h : ℝ) :
    reducedBilin (d := 6) 6 h u (fun ξ => a ξ • b) 0 (fun ξ => c ξ • b) 0 =
      ∫ ξ : 𝕊, (1 + 5 * ⟪u ξ, b⟫ ^ 2) *
        (gradInner (homExt a) (homExt c) ξ + h * a ξ * c ξ) ∂μ := by
  let V := fun ξ => a ξ • b
  let W := fun ξ => c ξ • b
  have hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ := ha.smul contDiffOn_const
  have hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ := hc.smul contDiffOn_const
  have iV := integrable_gradInner_add_mul (c := fun _ => h) continuousOn_const hV hW
  have hd (ξ : 𝕊) :
      gradInner (homExt V) (homExt W) ξ = gradInner (homExt a) (homExt c) ξ := by
    have da (v : 𝔼) : fderiv ℝ (homExt V) ξ v = fderiv ℝ (homExt a) ξ v • b :=
      congrArg (fun T => T v) ((hasFDerivAt_homExt_sphere ha ξ.2).smul_const b).fderiv
    have dc (v : 𝔼) : fderiv ℝ (homExt W) ξ v = fderiv ℝ (homExt c) ξ v • b :=
      congrArg (fun T => T v) ((hasFDerivAt_homExt_sphere hc ξ.2).smul_const b).fderiv
    unfold gradInner
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [da, dc, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hb]
    rw [one_pow, mul_one, RCLike.inner_apply, conj_trivial, mul_comm]
  obtain ⟨iD, he⟩ := mean_scalar hu hharm b ha hc h
  have h₁ (ξ : 𝔼) : ⟪u ξ, V ξ⟫ = a ξ * ⟪u ξ, b⟫ := real_inner_smul_right _ _ _
  have h₂ (ξ : 𝔼) : ⟪u ξ, W ξ⟫ = c ξ * ⟪u ξ, b⟫ := real_inner_smul_right _ _ _
  rw [reducedBilin_eq hu hharm 6 h hV hW 0 0]
  simp only [currentPairing, conformalField, zero_apply, map_zero, inner_zero_right,
    mul_zero, zero_mul, sub_zero, Finset.sum_const_zero, integral_zero, add_zero, h₁, h₂]
  rw [he, ← integral_const_mul, ← integral_add iV (iD.const_mul (6 - 1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hi : ⟪V ξ, W ξ⟫ = a ξ * c ξ := by
    rw [show V ξ = a ξ • b from rfl, show W ξ = c ξ • b from rfl,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hb, one_pow, mul_one]
  simp only [hd, hi]
  ring

end HarmonicMap
