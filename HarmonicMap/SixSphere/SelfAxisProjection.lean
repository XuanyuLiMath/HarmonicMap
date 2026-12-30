module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Link.MeanOfHeight
import HarmonicMap.SixSphere.ExteriorTail
import HarmonicMap.Sphere.GradPairing

/-!
# III.1.12. Directional derivatives in adjacent degrees

For the axis identities (AX), (AX1) and (AX2) in `main.tex`, project the directional
derivative of a smooth scalar field onto a positive degree. Integration by parts
against a harmonic polynomial reduces this to the two steps of multiplication
by the coordinate in that direction.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

private theorem axis_integral_parts {w p : (𝔼 6) → ℝ}
    (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) (hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ)
    (a : 𝔼 6) :
    (∫ ξ, p ξ * fderiv ℝ (homExt w) ξ a ∂(sphereMeasure (𝔼 6))) =
      6 * (∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (p ξ * w ξ) ∂(sphereMeasure (𝔼 6)))
        - ∫ ξ, w ξ * gradInner (homExt fun x => ⟪x, a⟫) (homExt p) ξ
            ∂(sphereMeasure (𝔼 6)) := by
  have hprod : ContDiffOn ℝ ∞ (homExt fun x => p x * w x) {0}ᶜ := hp.mul hw
  have hd : ∀ ξ : sphere (0 : 𝔼 6) 1, gradInner (homExt fun x => ⟪x, a⟫) (homExt p) ξ =
      fderiv ℝ (homExt p) ξ a := fun ξ => by
    rw [gradInner_comm, gradInner_homExt_inner_right hp a ξ.2]
  have h₁ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => p ξ * fderiv ℝ (homExt w) ξ a)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
        ((continuous_sphere_restrict hp.continuousOn).mul (continuous_sphere_restrict
          (contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hw a)).continuousOn))
  have h₂ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => w ξ * fderiv ℝ (homExt p) ξ a)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
        ((continuous_sphere_restrict hw.continuousOn).mul (continuous_sphere_restrict
          (contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hp a)).continuousOn))
  have h := sphere_integral_fderiv_homExt_apply hprod a
  simp_rw [hd]
  rw [eq_sub_iff_add_eq, ← integral_add h₁ h₂]
  norm_num only [Nat.cast_ofNat] at h
  rw [← h]
  exact integral_congr_ae (.of_forall fun ξ => (fderiv_homExt_mul hw hp ξ.2 a).symm)

private theorem axis_integral_steps {w p : (𝔼 6) → ℝ}
    (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) (a : 𝔼 6) {l : ℕ}
    {ψ : 𝓛 6} (hψ : ψ ∈ sphericalHarmonic 6 (l + 1))
    (hp : ψ =ᵐ[sphereMeasure (𝔼 6)] fun ξ => p ξ) :
    (∫ ξ, ⟪(ξ : 𝔼 6), a⟫ * (p ξ * w ξ) ∂(sphereMeasure (𝔼 6))) =
      ⟪dirStep 6 (l + 1) a (harmonicProj 6 l fun ξ => w ξ), ψ⟫
        + ⟪dirStep 6 (l + 1) a (harmonicProj 6 (l + 2) fun ξ => w ξ), ψ⟫ := by
  have hm := memLp_sphere_of_continuousOn_homExt 6 w hw.continuousOn
  have hmul : ⇑(sphereMul 6 a ψ) =ᵐ[sphereMeasure (𝔼 6)]
      fun ξ => ⟪(ξ : 𝔼 6), a⟫ * p ξ := by
    filter_upwards [coeFn_sphereMul 6 a ψ, hp] with ξ h₁ h₂
    rw [h₁, h₂]
  rw [← inner_add_left, harmonicProj_of_ae_eq hm.coeFn_toLp.symm,
    harmonicProj_of_ae_eq hm.coeFn_toLp.symm, ← dirStep_eq_neighbours,
    inner_dirStep_left _ _ _ hψ, real_inner_comm,
    inner_eq_integral_of_aeeq _ _ hmul hm.coeFn_toLp]
  exact integral_congr_ae (.of_forall fun ξ => (mul_assoc _ _ _).symm)

/-- In degree `l + 1`, the directional derivative raises degree `l` with coefficient
`-l` and lowers degree `l + 2` with coefficient `l + 7`. -/
theorem self_axis_projection {w : (𝔼 6) → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ)
    (a : 𝔼 6) (l : ℕ) :
    harmonicProj 6 (l + 1) (fun ξ => fderiv ℝ (homExt w) ξ a) =
      -(l : ℝ) • dirStep 6 (l + 1) a (harmonicProj 6 l (fun ξ => w ξ))
        + ((l : ℝ) + 7) • dirStep 6 (l + 1) a (harmonicProj 6 (l + 2) (fun ξ => w ξ)) := by
  have hm : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => fderiv ℝ (homExt w) ξ a) 2
      (sphereMeasure (𝔼 6)) := memLp_sphere_of_continuousOn_homExt 6 (conformalField w a)
        (contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hw a)).continuousOn
  suffices ∀ ψ ∈ sphericalHarmonic 6 (l + 1),
      ⟪harmonicProj 6 (l + 1) (fun ξ => fderiv ℝ (homExt w) ξ a) -
        (-(l : ℝ) • dirStep 6 (l + 1) a (harmonicProj 6 l (fun ξ => w ξ)) +
          ((l : ℝ) + 7) • dirStep 6 (l + 1) a (harmonicProj 6 (l + 2) (fun ξ => w ξ))), ψ⟫ = 0 by
    refine sub_eq_zero.mp (inner_self_eq_zero.mp (this _ ?_))
    exact Submodule.sub_mem _ (harmonicProj_mem _ _ _) (Submodule.add_mem _
      (Submodule.smul_mem _ _ (dirStep_mem _ _ _)) (Submodule.smul_mem _ _ (dirStep_mem _ _ _)))
  intro ψ hψ
  obtain ⟨P, hP, hP', hψP⟩ := exists_harmonicPoly_of_mem hψ
  rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm ψ _, inner_harmonicProj_eq_integral hψ hψP hm,
    axis_integral_parts hw (contDiffOn_homExt_evalPoly 6 P) a,
    integral_mul_gradInner_inner hw a hP hP' hψ hψP,
    axis_integral_steps (p := fun x => MvPolynomial.eval (fun i => x i) P) hw a hψ hψP]
  ring

end HarmonicMap
