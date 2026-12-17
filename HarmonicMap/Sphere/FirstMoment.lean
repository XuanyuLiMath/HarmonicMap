module

public import HarmonicMap.Calculus.ConformalField
public import HarmonicMap.Calculus.GradInner
public import HarmonicMap.Sphere.Green
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Sphere.RoundHarmonics
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Integrals of directional derivatives and weighted inequalities on the sphere

`∫ D(homExt g)(ξ) a = d ∫ ⟨ξ, a⟩ g` (integration by parts against the coordinate function
`⟨ξ, a⟩`, `main.tex` lines 395–401), the first moment of `u` in terms of `firstHarmonic u`, the
trace `∑ |Aᵗ b_α|² = (d + 1) ∫ |A ξ|²` of a linear map, and the weighted Cauchy–Schwarz inequality.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public section

namespace HarmonicMap

/-- `∫ D(homExt g)(ξ) a = d ∫ ⟨ξ, a⟩ g(ξ)` for a smooth scalar `g` on `S^d`. -/
theorem sphere_integral_fderiv_homExt_apply {d : ℕ} {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (a : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ ξ, fderiv ℝ (homExt g) ξ a ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (d : ℝ) * ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ * g ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hL : ContDiffOn ℝ ∞ (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, a⟫ : ℝ)))
      {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have h1 := sphere_green_identity d (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, a⟫ : ℝ)) g
    hL hg
  have h2 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, fderiv ℝ (homExt g) ξ a
      = gradInner (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, a⟫ : ℝ)))
          (homExt g) ξ := fun ξ => by
    rw [gradInner_comm, gradInner_homExt_inner_right hg a ξ.2]
  simp only [h2]
  rw [h1, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have h3 := laplacian_homExt_linear (innerSL ℝ a) (ξ : EuclideanSpace ℝ (Fin (d + 1))) ξ.2
  simp only [innerSL_apply_apply, finrank_euclideanSpace_fin, real_inner_comm _ a] at h3
  simp only [h3, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- `∫ ⟨ξ, a⟩ ⟨u, b⟩ = ⟨A a, b⟩ / (d + 1)` with `A = firstHarmonic u`. -/
theorem sphere_integral_inner_mul_inner {d k : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (a : EuclideanSpace ℝ (Fin (d + 1)))
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ * ⟪u ξ, b⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ⟪firstHarmonic u a, b⟫ / ((d : ℝ) + 1) := by
  have hcu : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ :=
    continuous_sphere_restrict hu.continuousOn
  have hca : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have h1 := firstHarmonic_apply u hcu a
  have h2 : (⟪∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ) • u ξ
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))), b⟫ : ℝ)
      = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ * ⟪u ξ, b⟫
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have hi : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ) • u ξ)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (hca.smul hcu)
    rw [real_inner_comm, ← integral_inner hi]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only [real_inner_smul_right, real_inner_comm b]
  rw [h1, real_inner_smul_left, h2, finrank_euclideanSpace_fin]
  push_cast
  field_simp

/-- `∑_α |Aᵗ b_α|² = (d + 1) ∫ |A ξ|²` for a linear `A` and an orthonormal target basis. -/
theorem sum_normSq_adjoint_eq_sphere_integral {d k : ℕ} {ι : Type*} [Fintype ι]
    (A : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ α, ‖ContinuousLinearMap.adjoint A (b α)‖ ^ 2
      = ((d : ℝ) + 1) * ∫ ξ, ‖A ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have h1 : ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)), ‖A ξ‖ ^ 2
      = ∑ α, (⟪ξ, ContinuousLinearMap.adjoint A (b α)⟫ : ℝ)
          * ⟪ξ, ContinuousLinearMap.adjoint A (b α)⟫ := fun ξ => by
    rw [← b.sum_sq_inner_left (A ξ)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    ring
  simp only [h1]
  rw [integral_finsetSum]
  · simp only [sphere_inner_moment, real_inner_self_eq_norm_sq]
    rw [← Finset.sum_div]
    field_simp
  · intro α _
    have hc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), ContinuousLinearMap.adjoint A (b α)⟫ : ℝ) :=
      continuous_subtype_val.inner continuous_const
    exact integrable_sphere_of_continuous d _ (hc.mul hc)

/-- Weighted Cauchy–Schwarz: `(∫ w f)² ≤ (∫ w) (∫ w f²)` for continuous `w ≥ 0` and `f`. -/
theorem sphere_sq_integral_mul_le {d : ℕ}
    {w f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hw : Continuous w)
    (hf : Continuous f) (hw0 : ∀ ξ, 0 ≤ w ξ) :
    (∫ ξ, w ξ * f ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) ^ 2
      ≤ (∫ ξ, w ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) *
        ∫ ξ, w ξ * f ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have i0 : Integrable w (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hw
  have i1 : Integrable (fun ξ => w ξ * f ξ) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hw.mul hf)
  have i2 : Integrable (fun ξ => w ξ * f ξ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hw.mul (hf.pow 2))
  have key : ∀ t : ℝ,
      0 ≤ (∫ ξ, w ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) * (t * t)
        + (2 * ∫ ξ, w ξ * f ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) * t
        + ∫ ξ, w ξ * f ξ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun t => by
    have h0 : 0 ≤ ∫ ξ, w ξ * (f ξ + t) ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integral_nonneg fun ξ => mul_nonneg (hw0 ξ) (sq_nonneg _)
    have h1 : ∀ ξ, w ξ * (f ξ + t) ^ 2
        = (w ξ * f ξ ^ 2 + 2 * t * (w ξ * f ξ)) + t ^ 2 * w ξ := fun ξ => by ring
    simp only [h1] at h0
    rw [integral_add (f := fun ξ => w ξ * f ξ ^ 2 + 2 * t * (w ξ * f ξ))
      (i2.add (i1.const_mul (2 * t))) (i0.const_mul (t ^ 2)),
      integral_add i2 (i1.const_mul (2 * t)), integral_const_mul, integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith

end HarmonicMap
