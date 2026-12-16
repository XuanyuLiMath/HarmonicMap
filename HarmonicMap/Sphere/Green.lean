module

public import HarmonicMap.Defs.GradInner
public import HarmonicMap.Defs.Sphere
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Calculus.Continuity
public import HarmonicMap.Sphere.Polar
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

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

/-- A function of the form `x ↦ ⟪P x, Q x⟫` with `P` continuous off the origin and `Q`
continuous, compactly supported and vanishing near the origin, is integrable: the product is
continuous everywhere (it vanishes near `0`) and compactly supported. -/
private theorem integrable_inner_of_continuousOn_compl {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {P Q : EuclideanSpace ℝ (Fin (d + 1)) → F}
    (hP : ContinuousOn P {0}ᶜ) (hQ : Continuous Q) (hQc : HasCompactSupport Q)
    (hQ0 : tsupport Q ⊆ {(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ) :
    Integrable (fun x => (⟪P x, Q x⟫ : ℝ)) volume := by
  have hsupp : Function.support (fun x => (⟪P x, Q x⟫ : ℝ)) ⊆ Function.support Q := by
    intro x hx
    rw [Function.mem_support] at hx ⊢
    exact fun hQx => hx (by rw [hQx, inner_zero_right])
  have hcs : HasCompactSupport (fun x => (⟪P x, Q x⟫ : ℝ)) :=
    hQc.mono' (hsupp.trans (subset_tsupport Q))
  have hcont : Continuous (fun x => (⟪P x, Q x⟫ : ℝ)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have h0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∉ tsupport Q := fun h => hQ0 h rfl
      have heq : (fun x => (⟪P x, Q x⟫ : ℝ)) =ᶠ[nhds 0] (fun _ => (0 : ℝ)) := by
        filter_upwards [((isClosed_tsupport Q).isOpen_compl).mem_nhds h0] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, inner_zero_right]
      exact continuousAt_const.congr heq.symm
    · exact (hP.continuousAt (isOpen_compl_singleton.mem_nhds (by simpa using hx))).inner
        hQ.continuousAt
  exact hcont.integrable_of_hasCompactSupport hcs

/-- Whole-space Green identity on `ℝ^{d+1}` against a radial cutoff supported away from `0`. -/
theorem wholeSpace_green_cutoff {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (f g : EuclideanSpace ℝ (Fin (d + 1)) → F) (η : ℝ → ℝ)
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hη0 : tsupport η ⊆ Set.Ioi 0) :
    ∫ x, gradInner (homExt f) (fun y => η ‖y‖ • homExt g y) x
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
      = - ∫ x, ⟪Δ (homExt f) x, η ‖x‖ • homExt g x⟫
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (d + 1))) with hb
  set G : EuclideanSpace ℝ (Fin (d + 1)) → F := fun y => η ‖y‖ • homExt g y with hGdef
  have hGapp : ∀ x, G x = η ‖x‖ • homExt g x := fun x => rfl
  simp only [← hGapp]
  -- `η` vanishes on a ball `B(0, a)`, so `G` vanishes there too.
  have h0nt : (0 : ℝ) ∉ tsupport η := fun h => by simpa using hη0 h
  obtain ⟨a, ha, haball⟩ := Metric.mem_nhds_iff.mp
    (((isClosed_tsupport η).isOpen_compl).mem_nhds h0nt)
  have hηvanish : ∀ y : EuclideanSpace ℝ (Fin (d + 1)), ‖y‖ < a → η ‖y‖ = 0 := by
    intro y hy
    refine image_eq_zero_of_notMem_tsupport (haball ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg y)]
    exact hy
  have hGvanish : ∀ y : EuclideanSpace ℝ (Fin (d + 1)), ‖y‖ < a → G y = 0 := fun y hy => by
    rw [hGapp, hηvanish y hy, zero_smul]
  -- `G` is smooth (vanishes near `0`) and compactly supported.
  have hGon : ContDiffOn ℝ ∞ G {0}ᶜ := by
    rw [hGdef]
    exact (hη.comp_contDiffOn
      (fun x hx => (contDiffAt_norm ℝ (by simpa using hx)).contDiffWithinAt)).smul hg
  have hGcd : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (d + 1))) ha] with y hy
      exact hGvanish y (by rwa [Metric.mem_ball, dist_zero_right] at hy)
    · exact hGon.contDiffAt (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  have hGcont : Continuous G := hGcd.continuous
  have hGdiff : ∀ x, DifferentiableAt ℝ G x := fun x => (hGcd.differentiable (by norm_num)) x
  have hGcs : HasCompactSupport G := by
    obtain ⟨R, hR⟩ := (hηc.isCompact.isBounded).subset_closedBall (0 : ℝ)
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R) ?_
    intro y hy
    rw [Function.mem_support, hGapp] at hy
    have hη0y : η ‖y‖ ≠ 0 := fun h => hy (by rw [h, zero_smul])
    have hmem : ‖y‖ ∈ tsupport η := subset_tsupport η (Function.mem_support.mpr hη0y)
    have := hR hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg y)] at this
    rw [Metric.mem_closedBall, dist_zero_right]
    exact this
  have hG0 : (0 : EuclideanSpace ℝ (Fin (d + 1))) ∉ tsupport G := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (d + 1))) ha] with y hy
    simpa using hGvanish y (by rwa [Metric.mem_ball, dist_zero_right] at hy)
  have hGsub : tsupport G ⊆ {(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rintro rfl
    exact hG0 hx
  -- Derivatives of the degree-`0` extension `homExt f` on `{0}ᶜ`.
  have hffAt : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 → ContDiffAt ℝ ∞ (homExt f) x :=
    fun x hx => hf.contDiffAt (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  -- Continuity of the first and second directional derivatives of `homExt f` off `0`.
  have hPB_contOn : ∀ i, ContinuousOn (fun x => fderiv ℝ (homExt f) x (b i))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro i x hx
    have hfd2 : ContDiffAt ℝ ∞ (fderiv ℝ (homExt f)) x :=
      (hffAt x (by simpa using hx)).fderiv_right (m := ∞) (by norm_num)
    exact (((ContinuousLinearMap.apply ℝ F (b i)).continuous.continuousAt).comp
      hfd2.continuousAt).continuousWithinAt
  have hPA_contOn : ∀ i, ContinuousOn
      (fun x => fderiv ℝ (fun y => fderiv ℝ (homExt f) y (b i)) x (b i))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro i x hx
    have hfd2 : ContDiffAt ℝ ∞ (fderiv ℝ (homExt f)) x :=
      (hffAt x (by simpa using hx)).fderiv_right (m := ∞) (by norm_num)
    have hf1 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (homExt f) y (b i)) x :=
      (ContinuousLinearMap.apply ℝ F (b i)).contDiff.contDiffAt.comp x hfd2
    exact (((ContinuousLinearMap.apply ℝ F (b i)).continuous.continuousAt).comp
      (hf1.fderiv_right (m := ∞) (by norm_num)).continuousAt).continuousWithinAt
  -- Pointwise `fderiv ∘ fderiv = iteratedFDeriv 2` off `0`.
  have hpoint : ∀ i, ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 →
      fderiv ℝ (fun y => fderiv ℝ (homExt f) y (b i)) x (b i)
        = iteratedFDeriv ℝ 2 (homExt f) x ![b i, b i] := by
    intro i x hx
    have hfd2 : DifferentiableAt ℝ (fderiv ℝ (homExt f)) x :=
      ((hffAt x hx).fderiv_right (m := ∞) (by norm_num)).differentiableAt (by norm_num)
    have hfd : HasFDerivAt (fun y => fderiv ℝ (homExt f) y (b i))
        ((ContinuousLinearMap.apply ℝ F (b i)).comp (fderiv ℝ (fderiv ℝ (homExt f)) x)) x :=
      (ContinuousLinearMap.apply ℝ F (b i)).hasFDerivAt.comp x hfd2.hasFDerivAt
    rw [hfd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [iteratedFDeriv_two_apply]
    simp
  -- Directional derivative of `G`: continuous, compactly supported, off `0`.
  have hdG_cont : ∀ i, Continuous (fun x => fderiv ℝ G x (b i)) := fun i =>
    (ContinuousLinearMap.apply ℝ F (b i)).continuous.comp (hGcd.continuous_fderiv (by norm_num))
  have hdG_cs : ∀ i, HasCompactSupport (fun x => fderiv ℝ G x (b i)) :=
    fun i => hGcs.fderiv_apply ℝ (b i)
  have hdG_sub : ∀ i, tsupport (fun x => fderiv ℝ G x (b i))
      ⊆ {(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ :=
    fun i => (tsupport_fderiv_apply_subset ℝ (b i)).trans hGsub
  -- Integrability of the inner-product integrands, in `innerSL` form (for integration by parts).
  have mkInt : ∀ (P Q : EuclideanSpace ℝ (Fin (d + 1)) → F), ContinuousOn P {0}ᶜ →
      Continuous Q → HasCompactSupport Q → tsupport Q ⊆ {(0 : EuclideanSpace ℝ (Fin (d + 1)))}ᶜ →
      Integrable (fun x => (innerSL ℝ) (P x) (Q x)) volume := by
    intro P Q hP hQ hQc hQ0
    refine (integrable_inner_of_continuousOn_compl hP hQ hQc hQ0).congr
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [innerSL_apply_apply]
  -- The pointwise second-derivative identity, as a function equality (both sides vanish at `0`).
  have hcongr : ∀ i,
      (fun x => (⟪fderiv ℝ (fun y => fderiv ℝ (homExt f) y (b i)) x (b i), G x⟫ : ℝ))
        = (fun x => (⟪iteratedFDeriv ℝ 2 (homExt f) x ![b i, b i], G x⟫ : ℝ)) := by
    intro i
    funext x
    by_cases hx : x = 0
    · subst hx; rw [hGvanish 0 (by simpa using ha), inner_zero_right, inner_zero_right]
    · rw [hpoint i x hx]
  -- Integrability of the Laplacian integrands (via the pointwise derivative identity).
  have hIntRHS : ∀ i,
      Integrable (fun x => (⟪iteratedFDeriv ℝ 2 (homExt f) x ![b i, b i], G x⟫ : ℝ)) volume := by
    intro i
    rw [← hcongr i]
    exact integrable_inner_of_continuousOn_compl (hPA_contOn i) hGcont hGcs hGsub
  -- Per-direction integration by parts.
  have ibp_i : ∀ i, (∫ x, (⟪fderiv ℝ (homExt f) x (b i), fderiv ℝ G x (b i)⟫ : ℝ) ∂volume)
      = - ∫ x, (⟪iteratedFDeriv ℝ 2 (homExt f) x ![b i, b i], G x⟫ : ℝ) ∂volume := by
    intro i
    have H := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) (B := innerSL ℝ) (v := b i)
      (f := fun x => fderiv ℝ (homExt f) x (b i)) (g := G)
      (mkInt _ G (hPA_contOn i) hGcont hGcs hGsub)
      (mkInt _ (fun x => fderiv ℝ G x (b i)) (hPB_contOn i) (hdG_cont i) (hdG_cs i) (hdG_sub i))
      (mkInt _ G (hPB_contOn i) hGcont hGcs hGsub)
      (fun x hx => by
        have hx0 : x ≠ 0 := by simpa using hGsub hx
        exact ((ContinuousLinearMap.apply ℝ F (b i)).hasFDerivAt.comp x
          (((hffAt x hx0).fderiv_right (m := ∞) (by norm_num)).differentiableAt
            (by norm_num)).hasFDerivAt).differentiableAt)
      (fun x _ => hGdiff x)
    -- `H` is stated with `innerSL ℝ`, which equals `⟪·,·⟫` definitionally; the `calc` reads it so.
    calc (∫ x, (⟪fderiv ℝ (homExt f) x (b i), fderiv ℝ G x (b i)⟫ : ℝ) ∂volume)
        = - ∫ x, (⟪fderiv ℝ (fun y => fderiv ℝ (homExt f) y (b i)) x (b i), G x⟫ : ℝ) ∂volume := H
      _ = - ∫ x, (⟪iteratedFDeriv ℝ 2 (homExt f) x ![b i, b i], G x⟫ : ℝ) ∂volume := by
          rw [neg_inj, hcongr i]
  -- LHS: unfold `gradInner` and exchange the finite sum with the integral.
  have hLHS : (∫ x, gradInner (homExt f) G x ∂volume)
      = ∑ i, ∫ x, (⟪fderiv ℝ (homExt f) x (b i), fderiv ℝ G x (b i)⟫ : ℝ) ∂volume := by
    rw [show (fun x => gradInner (homExt f) G x)
        = (fun x => ∑ i, (⟪fderiv ℝ (homExt f) x (b i), fderiv ℝ G x (b i)⟫ : ℝ)) from rfl]
    exact integral_finsetSum Finset.univ fun i _ =>
      integrable_inner_of_continuousOn_compl (hPB_contOn i) (hdG_cont i) (hdG_cs i) (hdG_sub i)
  -- RHS: expand the Laplacian in the orthonormal basis and exchange sum and integral.
  have hRHS : (∫ x, (⟪Δ (homExt f) x, G x⟫ : ℝ) ∂volume)
      = ∑ i, ∫ x, (⟪iteratedFDeriv ℝ 2 (homExt f) x ![b i, b i], G x⟫ : ℝ) ∂volume := by
    rw [show (fun x => (⟪Δ (homExt f) x, G x⟫ : ℝ))
        = (fun x => ∑ i, (⟪iteratedFDeriv ℝ 2 (homExt f) x ![b i, b i], G x⟫ : ℝ)) from by
      funext x
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (homExt f)]
      exact sum_inner _ _ _]
    exact integral_finsetSum Finset.univ fun i _ => hIntRHS i
  rw [hLHS, hRHS, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => ibp_i i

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

/-- `∫_{S^d} Δ g = 0` for smooth `g` (the closed-manifold divergence identity). For a target `F`
that is not complete the Bochner integral is `0` by convention, so the content is in the complete
case. -/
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
