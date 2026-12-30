module

public import HarmonicMap.Link.ColumnForms
import HarmonicMap.Calculus.Continuity
import HarmonicMap.Sphere.Green
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Scalar Jacobi pairings of prescribed fields

III.2B.1, `main.tex` lines 10891–10901. Applying Green's identity to
each factor of the height `u · v` leaves the contraction of their
derivatives. The harmonic map equation cancels the potential.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem mean_green_product {u v : 𝔼 → 𝔼}
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ)
    {ψ : 𝔼 → ℝ} (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) (ξ : 𝕊) :
    gradInner (homExt u) (homExt fun x => ψ x • v x) ξ +
        gradInner (homExt v) (homExt fun x => ψ x • u x) ξ =
      gradInner (homExt fun x => (⟪u x, v x⟫ : ℝ)) (homExt ψ) ξ +
        2 * (ψ ξ * gradInner (homExt u) (homExt v) ξ) := by
  have hp := hasFDerivAt_homExt_sphere hψ ξ.2
  have ds {w : 𝔼 → 𝔼} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) (a : 𝔼) :
      fderiv ℝ (homExt fun x => ψ x • w x) ξ a =
        ψ ξ • conformalField w a ξ + fderiv ℝ (homExt ψ) ξ a • w ξ := by
    have dw := hasFDerivAt_homExt_sphere hw ξ.2
    refine (congrArg (fun T => T a) (hp.fun_smul dw).fderiv).trans ?_
    simp only [homExt_apply_sphere ψ ξ.2, homExt_apply_sphere w ξ.2, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, conformalField]
  simp only [gradInner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ds hv, ds hu, fderiv_homExt_inner hu hv ξ.2]
  simp only [inner_add_right, real_inner_smul_right, RCLike.inner_apply, conj_trivial,
    conformalField]
  rw [real_inner_comm (fderiv ℝ (homExt v) _ _) (fderiv ℝ (homExt u) _ _),
    real_inner_comm (u ξ) (fderiv ℝ (homExt v) _ _)]
  ring

private theorem mean_green_zero {v g : 𝔼 → 𝔼}
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    let R := fun ξ : 𝕊 => gradInner (homExt v) (homExt g) ξ + ⟪Δ (homExt v) ξ, g ξ⟫
    Integrable R μ ∧ (∫ ξ, R ξ ∂μ) = 0 := by
  have i₁ := integrable_sphere_of_continuousOn 6 _
    (continuousOn_gradInner hv hg isOpen_compl_singleton)
  have cΔ : Continuous fun ξ : 𝕊 => Δ (homExt v) ξ :=
    (continuousOn_laplacian_of_contDiffOn hv isOpen_compl_singleton).comp_continuous
      continuous_subtype_val fun ξ => ne_of_mem_sphere ξ.2 one_ne_zero
  have i₂ := integrable_sphere_of_continuous 6 _
    (cΔ.inner (𝕜 := ℝ) (continuous_sphere_restrict hg.continuousOn))
  exact ⟨i₁.add i₂, (integral_add i₁ i₂).trans (by
    rw [sphere_green_identity 6 v g hv hg, neg_add_cancel])⟩

/-- The scalar Jacobi operator on the inner product of the link with a smooth field. -/
theorem self_mean_green {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ)
    {v : 𝔼 → 𝔼} (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ)
    (A : 𝔼 → 𝔼) (hA : ∀ ξ ∈ sphere (0 : 𝔼) 1, -Δ (homExt v) ξ = A ξ)
    {ψ : 𝔼 → ℝ} (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) :
    scalarJacobiBilin h u (fun ξ => ⟪u ξ, v ξ⟫) ψ =
      ∫ ξ : 𝕊, ψ ξ * (⟪u ξ, A ξ⟫ + h * ⟪u ξ, v ξ⟫ -
        2 * gradInner (homExt u) (homExt v) ξ) ∂μ := by
  have hq : ContDiffOn ℝ ∞ (homExt fun x => (⟪u x, v x⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ hv
  have iq : Integrable (fun ξ : 𝕊 =>
      gradInner (homExt fun x => (⟪u x, v x⟫ : ℝ)) (homExt ψ) ξ +
        (h - gradNormSq (homExt u) ξ) * (⟪u ξ, v ξ⟫ * ψ ξ)) μ := by
    refine (integrable_shiftedJacobiBilin h hu.contDiffOn hq hψ).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp [mul_comm]
  have h₁ := mean_green_zero (g := fun x => ψ x • v x) hu.contDiffOn (hψ.smul hv)
  have h₂ := mean_green_zero (g := fun x => ψ x • u x) hv (hψ.smul hu.contDiffOn)
  unfold scalarJacobiBilin
  refine (sub_zero _).symm.trans ?_
  rw [← h₁.2, ← integral_sub iq h₁.1]
  refine (sub_zero _).symm.trans ?_
  rw [← h₂.2, ← integral_sub (iq.sub' h₁.1) h₂.1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have he := eq_neg_of_add_eq_zero_left (hharm ξ ξ.2)
  rw [homExt_apply_sphere u ξ.2] at he
  have hp := mean_green_product hu.contDiffOn hv hψ ξ
  simp only [he, ← hA ξ ξ.2, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (Δ (homExt v) ξ) (u ξ)]
  linear_combination -hp

end HarmonicMap
