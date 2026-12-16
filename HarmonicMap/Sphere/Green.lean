module

public import HarmonicMap.Defs.GradInner
public import HarmonicMap.Defs.Sphere
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Calculus.Continuity
public import HarmonicMap.Sphere.Polar
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Green's identity on the sphere (extrinsic form)

For smooth `f, g` on `S^d`: `∫ ⟨∇f, ∇g⟩ = -∫ ⟨Δf, g⟩` (normalized measure), and its consequence
`∫ Δg = 0`. Calculus is extrinsic: derivatives and Laplacians are those of the degree-0
extensions. The proof integrates by parts on `ℝ^{d+1}` against a radial cutoff `η(‖x‖)` and
separates variables in polar coordinates (`main.tex` `pr:link` method): both sides acquire the
same positive radial factor `∫ r^d r⁻² η(r) dr`.
-/

open MeasureTheory
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public section

namespace HarmonicMap

/-- Product rule with Euler cancellation: against a degree-0 extension, a radial cutoff factors
out of `gradInner` (the cross term carries `D(homExt f)(x) x = 0`). -/
theorem gradInner_homExt_cutoff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f g : EuclideanSpace ℝ (Fin (d + 1)) → F) (η : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (hη : ContDiff ℝ ∞ η) {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0) :
    gradInner (homExt f) (fun y => η ‖y‖ • homExt g y) x
      = η ‖x‖ * gradInner (homExt f) (homExt g) x := by
  -- `homExt g` is differentiable at `x` (the complement of the origin is open).
  have hgx : DifferentiableAt ℝ (homExt g) x :=
    (hg.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  -- The radial derivative of `homExt f` vanishes (Euler's identity, degree `0`).
  have hrad : fderiv ℝ (homExt f) x x = 0 := fderiv_homExt_apply_self_eq_zero hf hx
  -- Derivative of `y ↦ η ‖y‖` at `x` is a scalar multiple of `innerSL ℝ x` (radial gradient).
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖y‖)
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt hx2
    have efun : (fun y : EuclideanSpace ℝ (Fin (d + 1)) => Real.sqrt (‖y‖ ^ 2))
        = fun y => ‖y‖ := funext fun y => Real.sqrt_sq (norm_nonneg y)
    rwa [efun] at h
  have hηd : HasDerivAt η (deriv η ‖x‖) ‖x‖ :=
    (hη.differentiable (by simp)).differentiableAt.hasDerivAt
  -- Product rule for the `fderiv` of `y ↦ η ‖y‖ • homExt g y`.
  have hG : HasFDerivAt (fun y => η ‖y‖ • homExt g y)
      (η ‖x‖ • fderiv ℝ (homExt g) x
        + (deriv η ‖x‖ • ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x))).smulRight
            (homExt g x)) x := by
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) => η ‖y‖)
        (deriv η ‖x‖ • ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x))) x :=
      hηd.comp_hasFDerivAt x hnorm
    exact hcomp.smul hgx.hasFDerivAt
  have hGfd := hG.fderiv
  -- Expand `gradInner` and substitute the product-rule derivative.
  simp only [gradInner]
  rw [hGfd]
  -- Abbreviations for the two derivatives, the cutoff gradient, the value and the basis.
  set A := fderiv ℝ (homExt f) x with hAdef
  set Dg := fderiv ℝ (homExt g) x with hDgdef
  set D := deriv η ‖x‖ • ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x)) with hDdef
  set bvec := homExt g x with hbvec
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (d + 1))) with hbdef
  -- Per summand: split the cutoff term off from the main `gradInner` term.
  have hterm : ∀ i, ⟪A (b i), (η ‖x‖ • Dg + D.smulRight bvec) (b i)⟫
      = η ‖x‖ * ⟪A (b i), Dg (b i)⟫ + D (b i) * ⟪A (b i), bvec⟫ := by
    intro i
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
      real_inner_smul_right]
  -- `D` is a scalar multiple of `innerSL ℝ x`, so `D v = c * ⟪x, v⟫`.
  have hDv : ∀ v, D v = deriv η ‖x‖ * (1 / (2 * Real.sqrt (‖x‖ ^ 2))) * 2 * ⟪x, v⟫ := by
    intro v
    rw [hDdef]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  -- Reconstruct `A x` from the orthonormal basis.
  have hrecon : ∑ i, ⟪x, b i⟫ * ⟪A (b i), bvec⟫ = ⟪A x, bvec⟫ := by
    have hxrepr : A x = ∑ i, ⟪b i, x⟫ • A (b i) := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
    rw [hxrepr, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_comm (b i) x]
  -- The cutoff cross term vanishes: it factors through the radial derivative `A x = 0`.
  have hcross : ∑ i, D (b i) * ⟪A (b i), bvec⟫ = 0 := by
    have hstep : ∑ i, D (b i) * ⟪A (b i), bvec⟫
        = deriv η ‖x‖ * (1 / (2 * Real.sqrt (‖x‖ ^ 2))) * 2
            * ∑ i, ⟪x, b i⟫ * ⟪A (b i), bvec⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hDv]; ring
    rw [hstep, hrecon, hrad, inner_zero_left, mul_zero]
  -- Assemble: the main term is `η ‖x‖` times the `gradInner`, the cross term is `0`.
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcross, add_zero]

/-- Whole-space Green identity on `ℝ^{d+1}` against a radial cutoff supported away from `0`. -/
theorem wholeSpace_green_cutoff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f g : EuclideanSpace ℝ (Fin (d + 1)) → F) (η : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : tsupport η ⊆ Set.Ioi 0) :
    ∫ x, gradInner (homExt f) (fun y => η ‖y‖ • homExt g y) x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      = - ∫ x, ⟪Δ (homExt f) x, η ‖x‖ • homExt g x⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- Green's first identity on `S^d`, polarized and extrinsic. -/
theorem sphere_green_identity (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, gradInner (homExt f) (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = - ∫ ξ, ⟪Δ (homExt f) ξ, g ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  obtain ⟨η, hη, hηc, hη0, hκpos⟩ := exists_radial_cutoff_pos d
  -- densities: continuity and degree `-2` homogeneity off the origin
  have hgi_cont : ContinuousOn (gradInner (homExt f) (homExt g))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    continuousOn_gradInner hf hg isOpen_compl_singleton
  have hgi_hom : ∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 →
      gradInner (homExt f) (homExt g) (r • x)
        = (r ^ 2)⁻¹ * gradInner (homExt f) (homExt g) x :=
    fun r hr x hx => gradInner_homExt_homExt_smul hf hg hr hx
  have hL_cont : ContinuousOn (fun x => ⟪Δ (homExt f) x, homExt g x⟫)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (continuousOn_laplacian_of_contDiffOn hf isOpen_compl_singleton).inner hg.continuousOn
  have hL_hom : ∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 →
      (⟪Δ (homExt f) (r • x), homExt g (r • x)⟫ : ℝ)
        = (r ^ 2)⁻¹ * ⟪Δ (homExt f) x, homExt g x⟫ := by
    intro r hr x hx
    rw [laplacian_homExt_smul hf hr hx, homExt_smul_eq g hr x, real_inner_smul_left]
  -- whole-space Green identity against the cutoff
  have hGreen := wholeSpace_green_cutoff f g η hf hg hη hηc hη0
  -- LHS: pull the cutoff out (`a.e.`, the origin is null), then split off the sphere
  have hLHS : (∫ x, gradInner (homExt f) (fun y => η ‖y‖ • homExt g y) x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ x, η ‖x‖ * gradInner (homExt f) (homExt g) x
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) 0] with x hx
    exact gradInner_homExt_cutoff f g η hf hg hη hx
  have hLHS2 := integral_radial_smul_homogeneousNegTwo
    (gradInner (homExt f) (homExt g)) η hgi_cont hgi_hom hη hηc hη0
  -- RHS: pull the cutoff out (everywhere), then split off the sphere
  have hRHS : (∫ x, ⟪Δ (homExt f) x, η ‖x‖ • homExt g x⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ x, η ‖x‖ * ⟪Δ (homExt f) x, homExt g x⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    exact real_inner_smul_right _ _ _
  have hRHS2 : (∫ x, η ‖x‖ * ⟪Δ (homExt f) x, homExt g x⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r)
          * ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
              ⟪Δ (homExt f) (u : EuclideanSpace ℝ (Fin (d + 1))),
                homExt g (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere :=
    integral_radial_smul_homogeneousNegTwo
      (fun x => ⟪Δ (homExt f) x, homExt g x⟫) η hL_cont hL_hom hη hηc hη0
  -- combine and cancel the positive radial weight
  rw [hLHS.trans hLHS2, hRHS.trans hRHS2, ← mul_neg] at hGreen
  have hκne : (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r) ≠ 0 := ne_of_gt hκpos
  have hAB := mul_left_cancel₀ hκne hGreen
  -- on the unit sphere, `homExt g` agrees with `g`
  have hsph : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (⟪Δ (homExt f) (u : EuclideanSpace ℝ (Fin (d + 1))),
          homExt g (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ)
        = ⟪Δ (homExt f) (u : EuclideanSpace ℝ (Fin (d + 1))),
            g (u : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    intro u
    have hnorm : ‖(u : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp u.2
    have hgu : homExt g (u : EuclideanSpace ℝ (Fin (d + 1)))
        = g (u : EuclideanSpace ℝ (Fin (d + 1))) := by
      simp [homExt, hnorm]
    rw [hgu]
  have hB2B : (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ⟪Δ (homExt f) (u : EuclideanSpace ℝ (Fin (d + 1))),
            homExt g (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere)
      = ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          ⟪Δ (homExt f) (u : EuclideanSpace ℝ (Fin (d + 1))),
            g (u : EuclideanSpace ℝ (Fin (d + 1)))⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere :=
    integral_congr_ae (Filter.Eventually.of_forall hsph)
  -- rescale raw surface measure to the normalized sphere measure
  unfold sphereMeasure
  simp only [integral_smul_measure]
  rw [hAB, hB2B, smul_neg]

/-- `∫_{S^d} Δ g = 0` for smooth `g` (the closed-manifold divergence identity). -/
theorem sphere_integral_laplacian_zero (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (g : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, Δ (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  -- For every `e : F` the inner product `∫ ⟪Δ (homExt g), e⟫` vanishes, by Green's identity
  -- applied to `(g, fun _ => e)`: the constant field has zero gradient, so its `gradInner` is `0`.
  have key : ∀ e : F, ∫ ξ, ⟪Δ (homExt g) ξ, e⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
    intro e
    have hconst : ContDiffOn ℝ ∞ (homExt (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => e)) {0}ᶜ := by
      change ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => e) {0}ᶜ
      exact contDiffOn_const
    have h := sphere_green_identity d g (fun _ => e) hg hconst
    have hptw : ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
        gradInner (homExt g) (homExt (fun _ => e)) ξ = 0 := by
      intro ξ
      have hfd : fderiv ℝ (homExt (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => e)) ξ = 0 := by
        change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => e) ξ = 0
        simp
      simp [gradInner, hfd]
    rw [show (∫ ξ, gradInner (homExt g) (homExt (fun _ => e)) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 by simp [hptw]] at h
    linarith [h]
  -- Conclude `∫ Δ (homExt g) = 0`: vector integral is `0` when all its inner products vanish.
  by_cases hC : CompleteSpace F
  · by_cases hI : Integrable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          Δ (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1))))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
    · refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hI (fun c => ?_)
      rw [← key c]
      exact integral_congr_ae (Filter.Eventually.of_forall (fun ξ => real_inner_comm _ _))
    · exact integral_undef hI
  · exact integral_of_not_completeSpace hC

end HarmonicMap
