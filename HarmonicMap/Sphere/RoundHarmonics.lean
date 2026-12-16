module

public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.Calculus.HomExt
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Degree-one spherical harmonics

The restriction of a linear map to `S^d` is an eigenfunction of the (extrinsic) sphere Laplacian
with eigenvalue `-d` (`main.tex` line 303, `λ₁ = d`), and `firstHarmonic` is the `L²` projection
onto degree-one harmonics (`main.tex` line 344).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public section

namespace HarmonicMap

/-- Pointwise formula for the first harmonic: `v y = (dim E) ∫ ⟪ξ, y⟫ u ξ`. -/
theorem firstHarmonic_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (u : E → F)
    (hu : Continuous (fun ξ : sphere (0 : E) 1 => u (ξ : E))) (y : E) :
    firstHarmonic u y
      = (Module.finrank ℝ E : ℝ) • ∫ ξ, ⟪(ξ : E), y⟫ • u (ξ : E) ∂(sphereMeasure E) := by
  -- The sphere subtype is compact (`E` finite-dimensional).
  have hcs : CompactSpace (sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  -- `sphereMeasure E` is a finite measure: its total mass is `a⁻¹ * a ≤ 1`.
  have hfin : IsFiniteMeasure (sphereMeasure E) := by
    refine ⟨?_⟩
    rw [sphereMeasure, smul_apply, smul_eq_mul]
    refine lt_of_le_of_lt ?_ ENNReal.one_lt_top
    rcases eq_or_ne ((volume : Measure E).toSphere Set.univ) 0 with h0 | h0
    · rw [h0]; simp
    · rcases eq_or_ne ((volume : Measure E).toSphere Set.univ) ⊤ with ht | ht
      · rw [ht]; simp
      · rw [ENNReal.inv_mul_cancel h0 ht]
  -- Continuity of the CLM-valued integrand `φ ξ = (innerSL ℝ ξ).smulRight (u ξ)`.
  have h1 : Continuous (fun ξ : sphere (0 : E) 1 => innerSL ℝ (ξ : E)) :=
    (innerSL ℝ).continuous.comp continuous_subtype_val
  have hφ_cont : Continuous
      (fun ξ : sphere (0 : E) 1 => (innerSL ℝ (ξ : E)).smulRight (u (ξ : E))) := by
    have h2 : Continuous (fun ξ : sphere (0 : E) 1 =>
        (ContinuousLinearMap.smulRightL ℝ E F) (innerSL ℝ (ξ : E))) :=
      (ContinuousLinearMap.smulRightL ℝ E F).continuous.comp h1
    simpa only [ContinuousLinearMap.smulRightL_apply_apply] using h2.clm_apply hu
  -- Integrability from continuity + compact support + finite measure.
  have hφ_int : Integrable
      (fun ξ : sphere (0 : E) 1 => (innerSL ℝ (ξ : E)).smulRight (u (ξ : E)))
      (sphereMeasure E) :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- Unfold `firstHarmonic`, apply the CLM at `y`, and swap application past the integral.
  unfold firstHarmonic
  rw [smul_apply, ContinuousLinearMap.integral_apply hφ_int]
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

-- Bridge: second iterated derivative along a line = diagonal second Fréchet derivative.
private lemma iteratedDeriv_two_comp_line
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} {x v : E} (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 = fderiv ℝ (fderiv ℝ f) x v v := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v t := fun t => by
    have h := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
    rw [zero_add, one_smul] at h
    exact h
  have hfdiff : ∀ᶠ y in nhds x, DifferentiableAt ℝ f y := by
    filter_upwards [hf.eventually (by norm_num)] with y hy using hy.differentiableAt (by norm_num)
  have hca : Filter.Tendsto (fun s : ℝ => x + s • v) (nhds 0) (nhds x) := by
    have hcont : Continuous (fun s : ℝ => x + s • v) := by fun_prop
    simpa using hcont.tendsto 0
  have hdg : ∀ᶠ t in nhds (0 : ℝ), DifferentiableAt ℝ f (x + t • v) := hca.eventually hfdiff
  have hg1 : ∀ᶠ t in nhds (0 : ℝ),
      HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f (x + t • v) v) t := by
    filter_upwards [hdg] with t ht
    exact ht.hasFDerivAt.comp_hasDerivAt t (hline t)
  have hderiv_eq : deriv (fun s : ℝ => f (x + s • v))
      =ᶠ[nhds (0 : ℝ)] fun t => fderiv ℝ f (x + t • v) v := by
    filter_upwards [hg1] with t ht using ht.deriv
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)
  have hsecond : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) v)
      (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have h := hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa using h
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq]
  exact hsecond.deriv

-- rpow value helper: `(r^2)^(-1/2) = r⁻¹` for `r ≥ 0`.
private lemma rpow_neg_half_sq {r : ℝ} (hr : 0 ≤ r) : (r ^ 2) ^ (-(1 : ℝ) / 2) = r⁻¹ := by
  rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]

-- 1-D second derivative of `t ↦ ‖ξ + t•w‖⁻¹ • (ξ + t•w)` at `0`, for unit `ξ, w`.
private lemma iteratedDeriv_two_normInvSmul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ξ w : E} (hξ : ‖ξ‖ = 1) (hw : ‖w‖ = 1) :
    iteratedDeriv 2 (fun t : ℝ => ‖ξ + t • w‖⁻¹ • (ξ + t • w)) 0
      = (3 * ⟪ξ, w⟫ ^ 2 - 1) • ξ + (-2 * ⟪ξ, w⟫) • w := by
  set a : ℝ := ⟪ξ, w⟫ with ha
  set q : ℝ → ℝ := fun t => 1 + 2 * a * t + t ^ 2 with hq_def
  -- `q t = ‖ξ + t•w‖²`.
  have hqeq : ∀ t : ℝ, ‖ξ + t • w‖ ^ 2 = q t := by
    intro t
    have h1 : ‖ξ + t • w‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * ⟪ξ, t • w⟫ + ‖t • w‖ ^ 2 := norm_add_sq_real ξ (t • w)
    rw [real_inner_smul_right, norm_smul, hξ, hw, Real.norm_eq_abs] at h1
    rw [h1, hq_def, ← ha, mul_one, sq_abs]; ring
  have hq0 : q 0 = 1 := by rw [hq_def]; ring
  -- `N t = (q t)^(-1/2) = ‖ξ + t•w‖⁻¹`.
  set N : ℝ → ℝ := fun t => (q t) ^ (-(1 : ℝ) / 2) with hN_def
  have hNval : ∀ t : ℝ, ‖ξ + t • w‖⁻¹ = N t := by
    intro t
    simp only [hN_def]
    rw [← hqeq t, rpow_neg_half_sq (norm_nonneg _)]
  -- Rewrite the target function to `N • (ξ + t•w)`.
  have hfun : (fun t : ℝ => ‖ξ + t • w‖⁻¹ • (ξ + t • w))
      = fun t : ℝ => N t • (ξ + t • w) := by
    funext t; rw [hNval t]
  rw [hfun]
  -- `q` is positive near `0`, so `(q ·)^p` is differentiable there.
  have hqne : ∀ᶠ t : ℝ in nhds 0, q t ≠ 0 := by
    have hcont : Continuous q := by rw [hq_def]; fun_prop
    have hmem : (0 : ℝ) ∈ q ⁻¹' ({0}ᶜ : Set ℝ) := by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, hq0]; norm_num
    exact Filter.eventually_of_mem ((isOpen_compl_singleton.preimage hcont).mem_nhds hmem)
      (fun t ht => by simpa using ht)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * a + 2 * t) t := by
    intro t
    rw [hq_def]
    have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * a * t + t ^ 2)
        (0 + 2 * a * 1 + (2 : ℕ) * t ^ (2 - 1)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 * a))).add
        (hasDerivAt_pow 2 t)
    convert h1 using 1
    push_cast; ring
  -- `W t = ξ + t•w` and its derivative.
  set W : ℝ → E := fun t => ξ + t • w with hW_def
  have hW_deriv : ∀ t : ℝ, HasDerivAt W w t := by
    intro t
    rw [hW_def]
    have h := (hasDerivAt_const t ξ).add ((hasDerivAt_id t).smul_const w)
    rw [zero_add, one_smul] at h
    exact h
  have hW0 : W 0 = ξ := by rw [hW_def]; simp
  -- `M t` is the derivative of `N` (from `rpow_const`).
  set M : ℝ → ℝ := fun t => (2 * a + 2 * t) * (-(1 : ℝ) / 2) * (q t) ^ (-(1 : ℝ) / 2 - 1)
    with hM_def
  have hN_deriv_ev : ∀ᶠ t : ℝ in nhds 0, HasDerivAt N (M t) t := by
    filter_upwards [hqne] with t ht
    exact (hq_deriv t).rpow_const (Or.inl ht)
  -- `deriv (N • W)` near `0`.
  have hNW_ev : ∀ᶠ t : ℝ in nhds 0,
      HasDerivAt (fun s : ℝ => N s • W s) (N t • w + M t • W t) t := by
    filter_upwards [hN_deriv_ev] with t ht
    exact ht.smul (hW_deriv t)
  have hderivNW : deriv (fun s : ℝ => N s • W s)
      =ᶠ[nhds 0] fun t => N t • w + M t • W t := by
    filter_upwards [hNW_ev] with t ht using ht.deriv
  -- Value `M 0 = -a` and derivative `HasDerivAt M (3a²-1) 0`.
  have hM0 : M 0 = -a := by
    have h : M 0 = (2 * a + 2 * 0) * (-(1 : ℝ) / 2) * (q 0) ^ (-(1 : ℝ) / 2 - 1) := by rw [hM_def]
    rw [h, hq0, Real.one_rpow]; ring
  have hM_deriv : HasDerivAt M (3 * a ^ 2 - 1) 0 := by
    have hu : HasDerivAt (fun t : ℝ => (2 * a + 2 * t) * (-(1 : ℝ) / 2))
        (2 * (-(1 : ℝ) / 2)) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => 2 * a + 2 * t) 2 0 := by
        have h := (hasDerivAt_const (0 : ℝ) (2 * a)).add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
        rw [zero_add, mul_one] at h
        exact h
      exact h0.mul_const (-(1 : ℝ) / 2)
    have hz : HasDerivAt (fun t : ℝ => (q t) ^ (-(1 : ℝ) / 2 - 1))
        ((2 * a + 2 * 0) * (-(1 : ℝ) / 2 - 1) * (q 0) ^ (-(1 : ℝ) / 2 - 1 - 1)) 0 :=
      (hq_deriv 0).rpow_const (Or.inl (by rw [hq0]; norm_num))
    have hmul := hu.mul hz
    rw [hM_def]
    convert hmul using 1
    rw [hq0, Real.one_rpow, Real.one_rpow]; ring
  -- Assemble the second derivative.
  have hID2 : iteratedDeriv 2 (fun t : ℝ => N t • W t) 0
      = deriv (deriv (fun t : ℝ => N t • W t)) 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [hID2, hderivNW.deriv_eq]
  have hNw0 : HasDerivAt (fun t : ℝ => N t • w) (M 0 • w) 0 :=
    ((hq_deriv 0).rpow_const (Or.inl (by rw [hq0]; norm_num))).smul_const w
  have hMW0 : HasDerivAt (fun t : ℝ => M t • W t) (M 0 • w + (3 * a ^ 2 - 1) • W 0) 0 :=
    hM_deriv.smul (hW_deriv 0)
  have hcombined : HasDerivAt (fun t : ℝ => N t • w + M t • W t)
      (M 0 • w + (M 0 • w + (3 * a ^ 2 - 1) • W 0)) 0 := hNw0.add hMW0
  rw [hcombined.deriv, hM0, hW0]
  module

/-- `Δ (homExt L) ξ = -(dim E - 1) • L ξ` on the unit sphere, for a continuous linear map `L`. -/
theorem laplacian_homExt_linear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (L : E →L[ℝ] F) (ξ : E) (hξ : ξ ∈ sphere (0 : E) 1) :
    Δ (homExt (fun x => L x)) ξ = (-((Module.finrank ℝ E : ℝ) - 1)) • L ξ := by
  have hξ1 : ‖ξ‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hξ
  have hξ0 : ξ ≠ 0 := by
    intro h; rw [h, norm_zero] at hξ1; exact one_ne_zero hξ1.symm
  set e := stdOrthonormalBasis ℝ E with he
  -- The normalization field `V x = ‖x‖⁻¹ • x`; `homExt L = L ∘ V`.
  set V : E → E := fun x => ‖x‖⁻¹ • x with hV_def
  have hVC2 : ContDiffAt ℝ 2 V ξ :=
    ((contDiffAt_norm ℝ hξ0).inv (by rw [hξ1]; norm_num)).smul contDiffAt_id
  -- `Δ V ξ = ∑ i, iteratedFDeriv ℝ 2 V ξ ![e i, e i]`.
  have hlap : Δ V ξ = ∑ i, iteratedFDeriv ℝ 2 V ξ ![e i, e i] :=
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis V e) ξ
  -- Each term equals the 1-D second derivative along `e i`.
  have hterm : ∀ i, iteratedFDeriv ℝ 2 V ξ ![e i, e i]
      = (3 * ⟪ξ, e i⟫ ^ 2 - 1) • ξ + (-2 * ⟪ξ, e i⟫) • e i := by
    intro i
    have hei : ‖e i‖ = 1 := e.orthonormal.1 i
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← iteratedDeriv_two_comp_line hVC2]
    exact iteratedDeriv_two_normInvSmul hξ1 hei
  -- Sum the terms.
  have hsum : (∑ i, ((3 * ⟪ξ, e i⟫ ^ 2 - 1) • ξ + (-2 * ⟪ξ, e i⟫) • e i))
      = (1 - (Module.finrank ℝ E : ℝ)) • ξ := by
    rw [Finset.sum_add_distrib]
    have e1 : (∑ i, (3 * ⟪ξ, e i⟫ ^ 2 - 1) • ξ)
        = (3 * ‖ξ‖ ^ 2 - (Module.finrank ℝ E : ℝ)) • ξ := by
      rw [← Finset.sum_smul]
      congr 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, e.sum_sq_inner_left ξ, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      simp
    have e2 : (∑ i, (-2 * ⟪ξ, e i⟫) • e i) = (-2 : ℝ) • ξ := by
      have hrw : ∀ i, (-2 * ⟪ξ, e i⟫) • e i = (-2 : ℝ) • (⟪ξ, e i⟫ • e i) :=
        fun i => by rw [mul_smul]
      rw [Finset.sum_congr rfl (fun i _ => hrw i), ← Finset.smul_sum]
      congr 1
      conv_rhs => rw [← e.sum_repr' ξ]
      exact Finset.sum_congr rfl (fun i _ => by rw [real_inner_comm])
    rw [e1, e2, hξ1, ← add_smul]; ring_nf
  -- Assemble.
  have hDV : Δ V ξ = (1 - (Module.finrank ℝ E : ℝ)) • ξ := by
    rw [hlap, Finset.sum_congr rfl (fun i _ => hterm i), hsum]
  have hcomp : homExt (fun x => L x) = ⇑L ∘ V := rfl
  rw [hcomp, hVC2.laplacian_CLM_comp_left, Function.comp_apply, hDV, map_smul]
  congr 1
  ring

/-- `firstHarmonic` kills the mean and reproduces the degree-one moments of `u`. -/
theorem firstHarmonic_projection (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (u : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    (∫ ξ, firstHarmonic u ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) ∧
    (∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • firstHarmonic u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  -- Continuity of `ξ ↦ u ξ` on the compact sphere subtype (for `firstHarmonic_apply`).
  have hu_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ) :=
    continuous_sphere_restrict hu.continuousOn
  -- `dim E = d + 1` as a real scalar.
  have hfr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) : ℝ) = (d : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]; push_cast; ring
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  -- `ξ ↦ ↑ξ` is integrable on the (compact) sphere subtype.
  have hintId : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        (ξ : EuclideanSpace ℝ (Fin (d + 1))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ continuous_subtype_val
  refine ⟨?_, ?_⟩
  · -- Part 1: `∫ v = firstHarmonic u (∫ ↑ξ dσ) = firstHarmonic u 0 = 0`, since the vector
    -- mean of the sphere vanishes (`sphere_inner_mean_zero` against every direction).
    have hmean : (∫ ξ, (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
      refine integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hintId (fun c => ?_)
      simp_rw [← real_inner_comm c]
      exact sphere_inner_mean_zero d c
    rw [ContinuousLinearMap.integral_comp_comm _ hintId, hmean, map_zero]
  · -- Part 2: `∫ ⟪ξ,a⟫•v = firstHarmonic u (∫ ⟪ξ,a⟫•ξ) = firstHarmonic u ((d+1)⁻¹•a)
    -- = (d+1)⁻¹•firstHarmonic u a = ∫ ⟪ξ,a⟫•u`, using the second sphere moment.
    intro a
    -- `ξ ↦ ⟪↑ξ, a⟫ • ↑ξ` is integrable.
    have cont_inner : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫) :=
      continuous_subtype_val.inner continuous_const
    have hintM : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • (ξ : EuclideanSpace ℝ (Fin (d + 1))))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (cont_inner.smul continuous_subtype_val)
    -- The weighted vector mean: `∫ ⟪↑ξ,a⟫ • ↑ξ = (d+1)⁻¹ • a` (test against every `b`).
    have hMaval : (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
          (ξ : EuclideanSpace ℝ (Fin (d + 1)))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = ((d : ℝ) + 1)⁻¹ • a := by
      refine ext_inner_right ℝ (fun b => ?_)
      have h1 : ⟪(∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
            (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))), b⟫
          = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ *
              ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
        rw [real_inner_comm, ← integral_inner hintM b]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
        simp only [real_inner_smul_right]
        rw [real_inner_comm b]
      rw [h1, sphere_inner_moment d a b, real_inner_smul_left]
      ring
    -- Pull the linear map out of the weighted integral.
    have hLHS : (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • firstHarmonic u ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = firstHarmonic u (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
            (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
      rw [← ContinuousLinearMap.integral_comp_comm _ hintM]
      refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
      simp only [map_smul]
    rw [hLHS, hMaval, map_smul, firstHarmonic_apply u hu_cont a, hfr, smul_smul,
      inv_mul_cancel₀ hd1, one_smul]

/-- The residual `w = u - ū - v` is `L²`-orthogonal to constants and to linear forms. -/
theorem firstHarmonic_residual_moments (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → F) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    (∫ ξ, (u ξ - sphereAverage u - firstHarmonic u ξ)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) ∧
    (∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
          (u ξ - sphereAverage u - firstHarmonic u ξ)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) := by
  -- Continuity of `u` and `v = firstHarmonic u` on the compact sphere subtype.
  have hu_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ) :=
    continuous_sphere_restrict hu.continuousOn
  have hv_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => firstHarmonic u ξ) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  -- Integrability of `u`, the constant mean `ū`, and `v` for the finite sphere measure.
  have iu : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u (ξ : EuclideanSpace ℝ (Fin (d + 1))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hu_cont
  have ic : Integrable
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => sphereAverage u)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := integrable_const _
  have iv : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => firstHarmonic u ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hv_cont
  -- `∫ u = ū` by definition of `sphereAverage`.
  have hbar : (∫ ξ, u (ξ : EuclideanSpace ℝ (Fin (d + 1)))
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = sphereAverage u := rfl
  refine ⟨?_, ?_⟩
  · -- Part 1: `∫ (u − ū − v) = ū − ū − 0 = 0`.
    have iuc : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := iu.sub ic
    rw [integral_sub iuc iv, integral_sub iu ic, integral_const, probReal_univ, one_smul, hbar,
      (firstHarmonic_projection d u hu).1]
    abel
  · -- Part 2: `∫ ⟪ξ,a⟫•(u − ū − v) = X − 0 − X = 0`.
    intro a
    have cont_inner : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫) :=
      continuous_subtype_val.inner continuous_const
    have iwu : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • u (ξ : EuclideanSpace ℝ (Fin (d + 1))))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (cont_inner.smul hu_cont)
    have iwc : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • sphereAverage u)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (cont_inner.smul continuous_const)
    have iwv : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
            firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (cont_inner.smul hv_cont)
    have iwuc : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • u (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            - ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • sphereAverage u)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := iwu.sub iwc
    -- The constant-weighted term vanishes: `∫ ⟪ξ,a⟫•ū = (∫ ⟪ξ,a⟫)•ū = 0•ū = 0`.
    have hconst : (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • sphereAverage u
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = (0 : F) := by
      rw [integral_smul_const, sphere_inner_mean_zero d a, zero_smul]
    simp only [smul_sub]
    rw [integral_sub iwuc iwv, integral_sub iwu iwc, hconst, (firstHarmonic_projection d u hu).2 a]
    abel

/-- The first harmonic `v` is `L²`-orthogonal to the residual `w = u - ū - v`. -/
theorem firstHarmonic_inner_residual_zero (d : ℕ) {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (u : EuclideanSpace ℝ (Fin (d + 1)) → F) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    ∫ ξ, ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  -- Standard orthonormal basis of the domain: `v ξ = ∑ i ⟪ξ, bᵢ⟫ • v bᵢ`, so the ξ-dependence
  -- of the first slot becomes scalar weights that commute past the `w`-moment integral.
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (d + 1))) with hb
  -- Continuity of `u`, `v = firstHarmonic u` and the residual `w` on the compact sphere subtype.
  have hu_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) :=
    continuous_sphere_restrict hu.continuousOn
  have hv_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have hw_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
          - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) :=
    (hu_cont.sub continuous_const).sub hv_cont
  -- For each basis vector `b i`: the scalar-weighted residual and the summand are integrable.
  have hgsmul_cont : ∀ i, Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b i⟫ •
          (u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
            - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))))) := fun i =>
    (continuous_subtype_val.inner continuous_const).smul hw_cont
  have hgsmul_int : ∀ i, Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b i⟫ •
          (u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
            - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun i =>
    integrable_sphere_of_continuous d _ (hgsmul_cont i)
  have hg_int : ∀ i, Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪firstHarmonic u (b i),
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b i⟫ •
            (u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
              - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))))⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun i =>
    integrable_sphere_of_continuous d _ (continuous_const.inner (hgsmul_cont i))
  -- Pointwise: `⟪v ξ, w ξ⟫ = ∑ i, ⟪v (b i), ⟪ξ, b i⟫ • w ξ⟫` by linearity of `v` in the basis.
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫
        = ∑ i, ⟪firstHarmonic u (b i),
            ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), b i⟫ •
              (u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
                - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))))⟫ := by
    intro ξ
    have hrepr : firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        = ∑ i, ⟪b i, (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ • firstHarmonic u (b i) := by
      conv_lhs => rw [← b.sum_repr' (ξ : EuclideanSpace ℝ (Fin (d + 1)))]
      rw [map_sum]
      simp only [map_smul]
    nth_rewrite 1 [hrepr]
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (b i)]
  -- Linearity of the integral + the degree-1 residual moment (`firstHarmonic_residual_moments`).
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum Finset.univ (fun i _ => hg_int i)]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [integral_inner (hgsmul_int i), (firstHarmonic_residual_moments d u hu).2 (b i),
    inner_zero_right]

/-- `L²` Pythagoras for `u = ū + v + w`: `∫ ‖u‖² - ‖ū‖² = ∫ ‖v‖² + ∫ ‖w‖²`. -/
theorem sphere_pythagoras (d : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (u : EuclideanSpace ℝ (Fin (d + 1)) → F)
    (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    (∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) -
        ‖sphereAverage u‖ ^ 2
      = (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) +
        ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Pointwise expansion `‖a + b + c‖² = ‖a‖²+‖b‖²+‖c‖²+2⟪a,b⟫+2⟪a,c⟫+2⟪b,c⟫`.
  have expand : ∀ a b c : F,
      ‖a + b + c‖ ^ 2
        = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫ + 2 * ⟪a, c⟫ + 2 * ⟪b, c⟫ := by
    intro a b c
    rw [norm_add_sq_real (a + b) c, norm_add_sq_real a b, inner_add_left]
    ring
  -- Continuity of the mean, first harmonic and residual on the (compact) sphere subtype.
  have hu_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ) :=
    continuous_sphere_restrict hu.continuousOn
  have hv_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => firstHarmonic u ξ) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have hw_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u ξ - sphereAverage u - firstHarmonic u ξ) :=
    (hu_cont.sub continuous_const).sub hv_cont
  -- Integrability of each term of the expanded integrand (continuity on a finite measure).
  have iv : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => firstHarmonic u ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hv_cont
  have iw : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u ξ - sphereAverage u - firstHarmonic u ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hw_cont
  have if1 : Integrable
      (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖sphereAverage u‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := integrable_const _
  have if2 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖firstHarmonic u ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hv_cont.norm.pow 2)
  have if3 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hw_cont.norm.pow 2)
  have if4 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        2 * ⟪sphereAverage u, firstHarmonic u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (Integrable.const_inner (sphereAverage u) iv).const_mul 2
  have if5 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        2 * ⟪sphereAverage u, u ξ - sphereAverage u - firstHarmonic u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (Integrable.const_inner (sphereAverage u) iw).const_mul 2
  have if6 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        2 * ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (continuous_const.mul (hv_cont.inner hw_cont))
  -- The constant term integrates to itself, the three cross terms to zero (via the children).
  have I1 : (∫ _ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ‖sphereAverage u‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = ‖sphereAverage u‖ ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  have I4 : (∫ ξ, 2 * ⟪sphereAverage u, firstHarmonic u ξ⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
    rw [integral_const_mul, integral_inner iv, (firstHarmonic_projection d u hu).1,
      inner_zero_right, mul_zero]
  have I5 : (∫ ξ, 2 * ⟪sphereAverage u, u ξ - sphereAverage u - firstHarmonic u ξ⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
    rw [integral_const_mul, integral_inner iw, (firstHarmonic_residual_moments d u hu).1,
      inner_zero_right, mul_zero]
  have I6 : (∫ ξ, 2 * ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
    rw [integral_const_mul, firstHarmonic_inner_residual_zero d u hu, mul_zero]
  -- Rewrite the integrand by the pointwise expansion (`u = ū + v + w`).
  have e1 : (∫ ξ, ‖u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ ξ, (‖sphereAverage u‖ ^ 2 + ‖firstHarmonic u ξ‖ ^ 2
          + ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          + 2 * ⟪sphereAverage u, firstHarmonic u ξ⟫
          + 2 * ⟪sphereAverage u, u ξ - sphereAverage u - firstHarmonic u ξ⟫
          + 2 * ⟪firstHarmonic u ξ, u ξ - sphereAverage u - firstHarmonic u ξ⟫)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    apply integral_congr_ae
    filter_upwards with ξ
    have h := expand (sphereAverage u) (firstHarmonic u ξ)
      (u ξ - sphereAverage u - firstHarmonic u ξ)
    rw [show sphereAverage u + firstHarmonic u ξ
          + (u ξ - sphereAverage u - firstHarmonic u ξ) = u ξ from by abel] at h
    exact h
  -- Partial sums of the first `k` terms, kept in pointwise `fun ξ => …` form so that
  -- `integral_add` can peel one term at a time.
  have hS2 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖sphereAverage u‖ ^ 2 + ‖firstHarmonic u ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := if1.add if2
  have hS3 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖sphereAverage u‖ ^ 2 + ‖firstHarmonic u ξ‖ ^ 2
          + ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := hS2.add if3
  have hS4 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖sphereAverage u‖ ^ 2 + ‖firstHarmonic u ξ‖ ^ 2
          + ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          + 2 * ⟪sphereAverage u, firstHarmonic u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := hS3.add if4
  have hS5 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ‖sphereAverage u‖ ^ 2 + ‖firstHarmonic u ξ‖ ^ 2
          + ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          + 2 * ⟪sphereAverage u, firstHarmonic u ξ⟫
          + 2 * ⟪sphereAverage u, u ξ - sphereAverage u - firstHarmonic u ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := hS4.add if5
  -- Split the integral of the six-term sum and evaluate each piece.
  rw [e1, integral_add hS5 if6, integral_add hS4 if5, integral_add hS3 if4,
    integral_add hS2 if3, integral_add if1 if2, I1, I4, I5, I6]
  ring


/-- The degree-0 extension of a polynomial restricted to the sphere is smooth off the origin. -/
theorem contDiffOn_homExt_evalPoly (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    ContDiffOn ℝ ∞
      (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => MvPolynomial.eval (fun i => x i) P))
      {0}ᶜ := by
  -- `homExt` of a `C^∞` function is `C^∞` off the origin, so it suffices that the polynomial map
  -- `x ↦ eval (fun i => x i) P` is `C^∞` on all of `EuclideanSpace`.
  refine contDiffOn_homExt_of_contDiffOn (ContDiff.contDiffOn ?_)
  -- Each coordinate projection `x ↦ x n` is `C^∞`: it is a continuous linear map.
  have hproj : ∀ n : Fin (d + 1),
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x n) := fun n => by
    simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) n).contDiff
  -- Build smoothness of the evaluation by induction on the polynomial: constants, sums, and
  -- multiplication by a coordinate are all `C^∞`-preserving.
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.add hq
  | mul_X p n hp => simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.mul (hproj n)

-- Smoothness of a polynomial evaluation on Euclidean space (coordinate projections are
-- continuous linear maps; built by induction on the polynomial).
private lemma contDiff_evalPoly (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) => MvPolynomial.eval (fun i => x i) P) := by
  have hproj : ∀ n : Fin (d + 1),
      ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => x n) := fun n => by
    simpa only [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) n).contDiff
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.add hq
  | mul_X p n hp => simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using hp.mul (hproj n)

-- Derivative of a polynomial evaluation along an affine line: chain rule through the
-- coordinates, proved by induction on the polynomial.
open MvPolynomial in
private lemma hasDerivAt_eval_line {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ)
    (ξ c : Fin (d + 1) → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => MvPolynomial.eval (fun k => ξ k + s * c k) P)
      (∑ k, c k * MvPolynomial.eval (fun k => ξ k + t * c k) (MvPolynomial.pderiv k P)) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, mul_zero,
      Finset.sum_const_zero]
    exact hasDerivAt_const t a
  | add p q hp hq =>
    have hfun : (fun s : ℝ => MvPolynomial.eval (fun k => ξ k + s * c k) (p + q))
        = (fun s : ℝ => MvPolynomial.eval (fun k => ξ k + s * c k) p)
          + fun s : ℝ => MvPolynomial.eval (fun k => ξ k + s * c k) q := by
      funext s; simp [MvPolynomial.eval_add]
    rw [hfun]
    have hsum : (∑ k, c k * MvPolynomial.eval (fun k => ξ k + t * c k)
          (MvPolynomial.pderiv k (p + q)))
        = (∑ k, c k * MvPolynomial.eval (fun k => ξ k + t * c k) (MvPolynomial.pderiv k p))
          + ∑ k, c k * MvPolynomial.eval (fun k => ξ k + t * c k) (MvPolynomial.pderiv k q) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_add, map_add, mul_add]
    rw [hsum]
    exact hp.add hq
  | mul_X p n hp =>
    have hfun : (fun s : ℝ => MvPolynomial.eval (fun k => ξ k + s * c k) (p * MvPolynomial.X n))
        = fun s : ℝ => MvPolynomial.eval (fun k => ξ k + s * c k) p * (ξ n + s * c n) := by
      funext s; simp [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ => ξ n + s * c n) (c n) t := by
      have h := (hasDerivAt_const t (ξ n)).add ((hasDerivAt_id t).mul_const (c n))
      rw [zero_add, one_mul] at h
      exact h
    have hmul := hp.mul hlin
    have hval : (∑ k, c k * MvPolynomial.eval (fun k => ξ k + t * c k)
          (MvPolynomial.pderiv k (p * MvPolynomial.X n)))
        = (∑ k, c k * MvPolynomial.eval (fun k => ξ k + t * c k) (MvPolynomial.pderiv k p))
            * (ξ n + t * c n)
          + MvPolynomial.eval (fun k => ξ k + t * c k) p * c n := by
      have hterm : ∀ k, c k * MvPolynomial.eval (fun k => ξ k + t * c k)
            (MvPolynomial.pderiv k (p * MvPolynomial.X n))
          = c k * MvPolynomial.eval (fun k => ξ k + t * c k) (MvPolynomial.pderiv k p)
              * (ξ n + t * c n)
            + MvPolynomial.eval (fun k => ξ k + t * c k) p
              * (c k * (if n = k then (1 : ℝ) else 0)) := by
        intro k
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X,
          MvPolynomial.pderiv_X, Pi.single_apply]
        rcases eq_or_ne n k with h | h <;> simp [h] <;> ring
      rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum]
      congr 1
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    rw [hval]
    convert hmul using 1

-- Second derivative along an affine line: the Hessian contracted with the direction twice.
open MvPolynomial in
private lemma iteratedDeriv_two_eval_line {d : ℕ} (P : MvPolynomial (Fin (d + 1)) ℝ)
    (ξ c : Fin (d + 1) → ℝ) :
    iteratedDeriv 2 (fun t : ℝ => MvPolynomial.eval (fun k => ξ k + t * c k) P) 0
      = ∑ k, ∑ l, c k * (c l *
          MvPolynomial.eval (fun k => ξ k) (MvPolynomial.pderiv l (MvPolynomial.pderiv k P))) := by
  classical
  have hderiv_fun : deriv (fun t : ℝ => MvPolynomial.eval (fun k => ξ k + t * c k) P)
      = fun t : ℝ => ∑ k, c k * MvPolynomial.eval (fun k => ξ k + t * c k)
          (MvPolynomial.pderiv k P) := by
    funext t; exact (hasDerivAt_eval_line P ξ c t).deriv
  have hsummand : ∀ k, HasDerivAt
      (fun t : ℝ => c k * MvPolynomial.eval (fun k => ξ k + t * c k) (MvPolynomial.pderiv k P))
      (c k * ∑ l, c l * MvPolynomial.eval (fun k => ξ k)
          (MvPolynomial.pderiv l (MvPolynomial.pderiv k P))) 0 := by
    intro k
    have h := (hasDerivAt_eval_line (MvPolynomial.pderiv k P) ξ c 0).const_mul (c k)
    simpa using h
  have hD : HasDerivAt
      (fun t : ℝ => ∑ k, c k * MvPolynomial.eval (fun k => ξ k + t * c k)
          (MvPolynomial.pderiv k P))
      (∑ k, c k * ∑ l, c l * MvPolynomial.eval (fun k => ξ k)
          (MvPolynomial.pderiv l (MvPolynomial.pderiv k P))) 0 := by
    exact HasDerivAt.fun_sum (fun k _ => hsummand k)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv_fun, hD.deriv]
  simp_rw [Finset.mul_sum]

-- Second derivatives at `0` of the radial rpow factor `t ↦ (1 + 2 a t + t²)^p`.
private lemma rpow_quadratic_derivs (a p : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ => (1 + 2 * a * t + t ^ 2) ^ p) 0 ∧
    (1 + 2 * a * (0 : ℝ) + (0 : ℝ) ^ 2) ^ p = 1 ∧
    deriv (fun t : ℝ => (1 + 2 * a * t + t ^ 2) ^ p) 0 = 2 * a * p ∧
    iteratedDeriv 2 (fun t : ℝ => (1 + 2 * a * t + t ^ 2) ^ p) 0
      = 2 * p + 4 * a ^ 2 * p * (p - 1) := by
  set q : ℝ → ℝ := fun t => 1 + 2 * a * t + t ^ 2 with hq_def
  have hq0 : q 0 = 1 := by rw [hq_def]; ring
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (2 * a + 2 * t) t := by
    intro t
    rw [hq_def]
    have h1 : HasDerivAt (fun t : ℝ => 1 + 2 * a * t + t ^ 2)
        (0 + 2 * a * 1 + (2 : ℕ) * t ^ (2 - 1)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (2 * a))).add
        (hasDerivAt_pow 2 t)
    convert h1 using 1
    push_cast; ring
  have hq_cd : ContDiffAt ℝ 2 q 0 := by rw [hq_def]; fun_prop
  have hqne : ∀ᶠ t : ℝ in nhds 0, q t ≠ 0 := by
    have hcont : Continuous q := by rw [hq_def]; fun_prop
    have hmem : (0 : ℝ) ∈ q ⁻¹' ({0}ᶜ : Set ℝ) := by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, hq0]; norm_num
    exact Filter.eventually_of_mem ((isOpen_compl_singleton.preimage hcont).mem_nhds hmem)
      (fun t ht => by simpa using ht)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : ContDiffAt ℝ 2 (fun t : ℝ => q t ^ p) 0 :=
      hq_cd.rpow_const_of_ne (ne_of_eq_of_ne hq0 one_ne_zero)
    simpa [hq_def] using this
  · rw [show (1 : ℝ) + 2 * a * (0 : ℝ) + (0 : ℝ) ^ 2 = 1 by ring, Real.one_rpow]
  · have hR : HasDerivAt (fun t : ℝ => q t ^ p) ((2 * a + 2 * 0) * p * q 0 ^ (p - 1)) 0 :=
      (hq_deriv 0).rpow_const (Or.inl (ne_of_eq_of_ne hq0 one_ne_zero))
    rw [hq0, Real.one_rpow] at hR
    have hd := hR.deriv
    simp only [hq_def] at hd ⊢
    rw [hd]; ring
  · set M : ℝ → ℝ := fun t => (2 * a + 2 * t) * p * q t ^ (p - 1) with hM_def
    have hderiv_ev : deriv (fun t : ℝ => q t ^ p) =ᶠ[nhds 0] M := by
      filter_upwards [hqne] with t ht
      exact ((hq_deriv t).rpow_const (Or.inl ht)).deriv
    have hM_deriv : HasDerivAt M (2 * p + 4 * a ^ 2 * p * (p - 1)) 0 := by
      have hu : HasDerivAt (fun t : ℝ => (2 * a + 2 * t) * p) (2 * p) 0 := by
        have h0 : HasDerivAt (fun t : ℝ => 2 * a + 2 * t) 2 0 := by
          have h := (hasDerivAt_const (0 : ℝ) (2 * a)).add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
          rw [zero_add, mul_one] at h
          exact h
        exact h0.mul_const p
      have hz : HasDerivAt (fun t : ℝ => q t ^ (p - 1))
          ((2 * a + 2 * 0) * (p - 1) * q 0 ^ (p - 1 - 1)) 0 :=
        (hq_deriv 0).rpow_const (Or.inl (ne_of_eq_of_ne hq0 one_ne_zero))
      have hmul := hu.mul hz
      rw [hM_def]
      convert hmul using 1
      rw [hq0, Real.one_rpow, Real.one_rpow]; ring
    have h2 : iteratedDeriv 2 (fun t : ℝ => q t ^ p) 0 = deriv M 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
        hderiv_ev.deriv_eq]
    simp only [hq_def] at h2 ⊢
    rw [h2, hM_deriv.deriv]

-- The (extrinsic) Laplacian of a scalar `C²` field is the sum of its second derivatives along
-- the coordinate lines of the standard orthonormal basis.
private lemma laplacian_scalar_eq_sum_line {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ} {ξ : E}
    (hg : ContDiffAt ℝ 2 g ξ) :
    Δ g ξ = ∑ i, iteratedDeriv 2 (fun t : ℝ => g (ξ + t • stdOrthonormalBasis ℝ E i)) 0 := by
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g
    (stdOrthonormalBasis ℝ E)) ξ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← iteratedDeriv_two_comp_line hg]

/-- Eigenvalue bridge: for a harmonic homogeneous polynomial `P` of degree `j`,
`Δ (homExt P) = -λ_j P` on `S^d`, `λ_j = j (j + d - 1)` (`main.tex` lines 327–329). -/
theorem laplacian_homExt_harmonicPoly (d j : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ)
    (hP : P.IsHomogeneous j)
    (hΔ : ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P) = 0)
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Δ (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => MvPolynomial.eval (fun i => x i) P)) ξ
      = -(sphericalEigenvalue d j) * MvPolynomial.eval (fun i => ξ i) P := by
  classical
  set Pe : EuclideanSpace ℝ (Fin (d + 1)) → ℝ :=
    fun x => MvPolynomial.eval (fun i => x i) P with hPe_def
  set G : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := homExt Pe with hG_def
  set e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (d + 1))) with he_def
  -- Basic facts about the sphere point `ξ`.
  have hξ1 : ‖ξ‖ = 1 := by rwa [mem_sphere_zero_iff_norm] at hξ
  have hξ0 : ξ ≠ 0 := by
    intro h; rw [h, norm_zero] at hξ1; exact one_ne_zero hξ1.symm
  have hξmem : ξ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact hξ0
  -- Smoothness of `Pe` and of its degree-0 extension `G`.
  have hPe_cd : ContDiff ℝ ∞ Pe := contDiff_evalPoly d P
  have hG_cdon : ContDiffOn ℝ ∞ G {0}ᶜ := contDiffOn_homExt_evalPoly d P
  have hG_cd : ContDiffAt ℝ 2 G ξ :=
    (hG_cdon.contDiffAt (isOpen_compl_singleton.mem_nhds hξmem)).of_le (by norm_num)
  -- `G x = ‖x‖⁻ʲ · Pe x` (Euler scaling of a homogeneous polynomial).
  have hGval : ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      G x = (‖x‖⁻¹) ^ j * MvPolynomial.eval (fun i => x i) P := by
    intro x
    have hcoord : (fun i => (‖x‖⁻¹ • x) i) = ‖x‖⁻¹ • (fun i => x i) := by
      funext i; simp
    rw [hG_def]
    change MvPolynomial.eval (fun i => (‖x‖⁻¹ • x) i) P = _
    rw [hcoord, hP.eval_smul]
  -- `Pe = ‖·‖ʲ · G` off the origin.
  have hPeval : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 →
      MvPolynomial.eval (fun i => x i) P = ‖x‖ ^ j * G x := by
    intro x hx
    rw [hGval x, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),
      one_pow, one_mul]
  -- On the sphere `G ξ = Pe ξ`.
  have hGξ : G ξ = MvPolynomial.eval (fun i => ξ i) P := by
    rw [hGval ξ, hξ1, inv_one, one_pow, one_mul]
  -- `‖y‖ʲ = (‖y‖²)^(j/2)`.
  have hrpow : ∀ y : EuclideanSpace ℝ (Fin (d + 1)),
      (‖y‖ ^ 2) ^ ((j : ℝ) / 2) = ‖y‖ ^ j := by
    intro y
    rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y), ← Real.rpow_natCast ‖y‖ j]
    congr 1
    push_cast; ring
  -- Euler's identity in degree 0: the radial derivative of `G` vanishes.
  have hEuler : ∑ i, ⟪ξ, e i⟫ * fderiv ℝ G ξ (e i) = 0 := by
    have hsum : ∑ i, ⟪ξ, e i⟫ • e i = ξ := by
      rw [show (∑ i, ⟪ξ, e i⟫ • e i) = ∑ i, ⟪e i, ξ⟫ • e i from
        Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]]
      exact e.sum_repr' ξ
    have h1 : ∑ i, ⟪ξ, e i⟫ * fderiv ℝ G ξ (e i) = fderiv ℝ G ξ ξ := by
      calc ∑ i, ⟪ξ, e i⟫ * fderiv ℝ G ξ (e i)
          = ∑ i, fderiv ℝ G ξ (⟪ξ, e i⟫ • e i) := by
            refine Finset.sum_congr rfl fun i _ => ?_; rw [map_smul, smul_eq_mul]
        _ = fderiv ℝ G ξ (∑ i, ⟪ξ, e i⟫ • e i) := by rw [map_sum]
        _ = fderiv ℝ G ξ ξ := by rw [hsum]
    rw [h1]
    exact fderiv_homExt_apply_self_eq_zero hG_cdon hξ0
  -- Parseval: `∑ᵢ (eᵢ)ₖ (eᵢ)ₗ = δₖₗ`.
  have hpars : ∀ k l : Fin (d + 1), (∑ i, e i k * e i l) = (if l = k then (1 : ℝ) else 0) := by
    intro k l
    have hmul := e.sum_inner_mul_inner (EuclideanSpace.single k (1 : ℝ))
      (EuclideanSpace.single l (1 : ℝ))
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
      one_mul, conj_trivial, PiLp.single_apply] at hmul
    rw [← hmul]
  -- Per-direction product expansion of `iteratedDeriv 2 (Pe along eᵢ)`.
  have hterm2 : ∀ i, iteratedDeriv 2 (fun t : ℝ => Pe (ξ + t • e i)) 0
      = iteratedDeriv 2 (fun t : ℝ => G (ξ + t • e i)) 0
        + 2 * (2 * ⟪ξ, e i⟫ * ((j : ℝ) / 2)) * fderiv ℝ G ξ (e i)
        + (2 * ((j : ℝ) / 2) + 4 * ⟪ξ, e i⟫ ^ 2 * ((j : ℝ) / 2) * ((j : ℝ) / 2 - 1)) * G ξ := by
    intro i
    set a : ℝ := ⟪ξ, e i⟫ with ha_def
    set p : ℝ := (j : ℝ) / 2 with hp_def
    obtain ⟨hR_cd, hR0, hRderiv, hRdd⟩ := rpow_quadratic_derivs a p
    have hei1 : ‖e i‖ = 1 := e.orthonormal.1 i
    have hnormsq : ∀ t : ℝ, ‖ξ + t • e i‖ ^ 2 = 1 + 2 * a * t + t ^ 2 := by
      intro t
      have h1 : ‖ξ + t • e i‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * ⟪ξ, t • e i⟫ + ‖t • e i‖ ^ 2 :=
        norm_add_sq_real ξ (t • e i)
      rw [real_inner_smul_right, norm_smul, hξ1, hei1, Real.norm_eq_abs] at h1
      rw [h1, ← ha_def, mul_one, sq_abs]; ring
    have hne_ev : ∀ᶠ t : ℝ in nhds 0, ξ + t • e i ≠ 0 := by
      have hcont : Continuous (fun t : ℝ => ξ + t • e i) := by fun_prop
      have hmem : (0 : ℝ) ∈ (fun t : ℝ => ξ + t • e i) ⁻¹' ({0}ᶜ : Set _) := by
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, zero_smul, add_zero]
        exact hξ0
      exact Filter.eventually_of_mem ((isOpen_compl_singleton.preimage hcont).mem_nhds hmem)
        (fun t ht => by simpa using ht)
    have hEq : (fun t : ℝ => Pe (ξ + t • e i))
        =ᶠ[nhds 0] (fun t : ℝ => (1 + 2 * a * t + t ^ 2) ^ p * G (ξ + t • e i)) := by
      filter_upwards [hne_ev] with t ht
      simp only [hPe_def]
      rw [hPeval (ξ + t • e i) ht, ← hrpow (ξ + t • e i), hnormsq t, hp_def]
    have hline_cd : ContDiffAt ℝ 2 (fun t : ℝ => ξ + t • e i) 0 := by fun_prop
    have hcd2 : ContDiffAt ℝ 2 (fun t : ℝ => G (ξ + t • e i)) 0 := by
      have h : ContDiffAt ℝ 2 (G ∘ fun t : ℝ => ξ + t • e i) 0 :=
        ContDiffAt.comp 0 (by simpa using hG_cd) hline_cd
      exact h
    have hg0 : G (ξ + (0 : ℝ) • e i) = G ξ := by rw [zero_smul, add_zero]
    have hgderiv : deriv (fun t : ℝ => G (ξ + t • e i)) 0 = fderiv ℝ G ξ (e i) := by
      have hline : HasDerivAt (fun t : ℝ => ξ + t • e i) (e i) 0 := by
        have h := (hasDerivAt_const (0 : ℝ) ξ).add ((hasDerivAt_id (0 : ℝ)).smul_const (e i))
        rw [zero_add, one_smul] at h
        exact h
      have hGdiff : DifferentiableAt ℝ G ξ := hG_cd.differentiableAt (by norm_num)
      exact (HasFDerivAt.comp_hasDerivAt_of_eq 0 hGdiff.hasFDerivAt hline
        (by rw [zero_smul, add_zero])).deriv
    rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hEq,
      show (fun t : ℝ => (1 + 2 * a * t + t ^ 2) ^ p * G (ξ + t • e i))
        = (fun t : ℝ => (1 + 2 * a * t + t ^ 2) ^ p) * fun t : ℝ => G (ξ + t • e i) from rfl,
      iteratedDeriv_mul hR_cd hcd2, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [show (2 : ℕ) - 0 = 2 from rfl, show (2 : ℕ) - 1 = 1 from rfl,
      show (2 : ℕ) - 2 = 0 from rfl, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
      Nat.cast_one, Nat.cast_ofNat, iteratedDeriv_zero, iteratedDeriv_one, hR0, hRderiv, hRdd,
      hg0, hgderiv]
    ring
  -- Summed product expansion equals `Δ G ξ + λⱼ · G ξ`.
  have key : ∑ i, iteratedDeriv 2 (fun t : ℝ => Pe (ξ + t • e i)) 0
      = Δ G ξ + sphericalEigenvalue d j * G ξ := by
    have hL := laplacian_scalar_eq_sum_line (g := G) hG_cd
    rw [← he_def] at hL
    -- cross term vanishes (Euler)
    have hY : ∑ i, 2 * (2 * ⟪ξ, e i⟫ * ((j : ℝ) / 2)) * fderiv ℝ G ξ (e i) = 0 := by
      rw [show (∑ i, 2 * (2 * ⟪ξ, e i⟫ * ((j : ℝ) / 2)) * fderiv ℝ G ξ (e i))
          = 2 * (j : ℝ) * ∑ i, ⟪ξ, e i⟫ * fderiv ℝ G ξ (e i) from ?_]
      · rw [hEuler, mul_zero]
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    -- radial term gives the eigenvalue
    have hZ : (∑ i, (2 * ((j : ℝ) / 2) + 4 * ⟪ξ, e i⟫ ^ 2 * ((j : ℝ) / 2) * ((j : ℝ) / 2 - 1))
          * G ξ) = sphericalEigenvalue d j * G ξ := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [show (∑ i, 4 * ⟪ξ, e i⟫ ^ 2 * ((j : ℝ) / 2) * ((j : ℝ) / 2 - 1))
          = 4 * ((j : ℝ) / 2) * ((j : ℝ) / 2 - 1) * ∑ i, ⟪ξ, e i⟫ ^ 2 from ?_]
      · rw [e.sum_sq_inner_left ξ, hξ1]
        simp only [sphericalEigenvalue, nsmul_eq_mul, finrank_euclideanSpace_fin]
        push_cast; ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm2]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hL, hY, hZ, add_zero]
  -- Harmonicity: the summed second derivatives of `Pe` vanish.
  have harmonic : ∑ i, iteratedDeriv 2 (fun t : ℝ => Pe (ξ + t • e i)) 0 = 0 := by
    have hline : ∀ i, (fun t : ℝ => Pe (ξ + t • e i))
        = fun t : ℝ => MvPolynomial.eval (fun k => ξ k + t * e i k) P := by
      intro i; funext t
      simp only [hPe_def]
      congr 1
    have hterm : ∀ i, iteratedDeriv 2 (fun t : ℝ => Pe (ξ + t • e i)) 0
        = ∑ k, ∑ l, e i k * (e i l * MvPolynomial.eval (fun k => ξ k)
            (MvPolynomial.pderiv l (MvPolynomial.pderiv k P))) := by
      intro i; rw [hline i]
      exact iteratedDeriv_two_eval_line P (fun k => ξ k) (fun k => e i k)
    have hswap : ∀ k, (∑ i, ∑ l, e i k * (e i l *
          MvPolynomial.eval (fun k => ξ k) (MvPolynomial.pderiv l (MvPolynomial.pderiv k P))))
        = ∑ l, (∑ i, e i k * e i l) *
            MvPolynomial.eval (fun k => ξ k) (MvPolynomial.pderiv l (MvPolynomial.pderiv k P)) := by
      intro k
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hcollapse : ∀ k, (∑ l, (if l = k then (1 : ℝ) else 0) *
          MvPolynomial.eval (fun k => ξ k) (MvPolynomial.pderiv l (MvPolynomial.pderiv k P)))
        = MvPolynomial.eval (fun k => ξ k) (MvPolynomial.pderiv k (MvPolynomial.pderiv k P)) := by
      intro k
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp_rw [hswap, hpars, hcollapse]
    rw [← map_sum (MvPolynomial.eval (fun k => ξ k)), hΔ, map_zero]
  -- Combine.
  have hfinal : Δ G ξ + sphericalEigenvalue d j * G ξ = 0 := by rw [← key]; exact harmonic
  have hres : Δ G ξ = -(sphericalEigenvalue d j) * G ξ := by linear_combination hfinal
  rw [hres, hGξ]

/-- A homogeneous polynomial of degree `0` evaluates to a constant. -/
theorem evalPoly_homogeneous_zero_const (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ)
    (hP : P.IsHomogeneous 0) :
    ∃ c : ℝ, ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
      MvPolynomial.eval (fun i => x i) P = c := by
  -- Degree-0 homogeneity means total degree 0, hence `P = C (coeff 0 P)`; the evaluation of a
  -- constant polynomial is that constant.
  have hd : P.totalDegree = 0 :=
    (MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin (d + 1))).mpr hP
  have hC : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  refine ⟨P.coeff 0, fun x => ?_⟩
  conv_lhs => rw [hC]
  rw [MvPolynomial.eval_C]

/-- A homogeneous polynomial of degree `1` evaluates to a linear form `ξ ↦ ⟪ξ, a⟫`. -/
theorem evalPoly_homogeneous_one_linear (d : ℕ) (Q : MvPolynomial (Fin (d + 1)) ℝ)
    (hQ : Q.IsHomogeneous 1) :
    ∃ a : EuclideanSpace ℝ (Fin (d + 1)), ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
      MvPolynomial.eval (fun i => ξ i) Q = ⟪ξ, a⟫ := by
  -- Degree-one homogeneity means `Q` lies in the span of the coordinate polynomials `X i`.
  have hmem : Q ∈ MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℝ 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 Q).mpr hQ
  rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X] at hmem
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  -- The direction vector is the coefficient tuple `c`.
  refine ⟨WithLp.toLp 2 c, fun ξ => ?_⟩
  rw [← hc]
  simp only [MvPolynomial.eval_sum, MvPolynomial.smul_eval, MvPolynomial.eval_X,
    PiLp.inner_apply, Real.inner_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end HarmonicMap
