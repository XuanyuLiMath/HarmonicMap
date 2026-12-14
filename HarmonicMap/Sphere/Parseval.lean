module

public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Calculus.GradInner
public import HarmonicMap.Analysis.L2Parseval
public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Sphere.Green
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Parseval identities for spherical harmonics

`main.tex` lines 324–339: for a smooth `g` on `S^d`, `∫ g² = ∑_j ‖Π_j g‖²` and
`∫ |∇g|² = ∑_j λ_j ‖Π_j g‖²` (extrinsic gradient of the degree-0 extension); `Π₀ g = 0` and
`Π₁ g = 0` when `g` is orthogonal to constants, respectively to linear forms; `λ_j ≥ 2(d + 1)`
for `j ≥ 2`. General `d`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public section

namespace HarmonicMap

/-- Distinct degrees with equal eigenvalues only occur for `d = 0`, `{i, j} = {0, 1}`. -/
theorem sphericalEigenvalue_eq_imp (d : ℕ) {i j : ℕ} (hij : i ≠ j)
    (h : sphericalEigenvalue d i = sphericalEigenvalue d j) : d = 0 ∧ i + j = 1 := by
  sorry

/-- Harmonic homogeneous polynomials of distinct degrees are `L²(S^d)`-orthogonal. -/
theorem harmonicPoly_integral_orthogonal (d : ℕ) {i j : ℕ} (hij : i ≠ j)
    (P Q : MvPolynomial (Fin (d + 1)) ℝ)
    (hP : P.IsHomogeneous i)
    (hP' : (∑ k, (MvPolynomial.pderiv k) ((MvPolynomial.pderiv k) P)) = 0)
    (hQ : Q.IsHomogeneous j)
    (hQ' : (∑ k, (MvPolynomial.pderiv k) ((MvPolynomial.pderiv k) Q)) = 0) :
    ∫ ξ, MvPolynomial.eval (fun k => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k) P
        * MvPolynomial.eval (fun k => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k) Q
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  classical
  have hPc := contDiffOn_homExt_evalPoly d P
  have hQc := contDiffOn_homExt_evalPoly d Q
  have gPQ := sphere_green_identity d (fun x => MvPolynomial.eval (fun i => x i) P)
      (fun x => MvPolynomial.eval (fun i => x i) Q) hPc hQc
  have gQP := sphere_green_identity d (fun x => MvPolynomial.eval (fun i => x i) Q)
      (fun x => MvPolynomial.eval (fun i => x i) P) hQc hPc
  -- Name the target integral.
  set I : ℝ := ∫ ξ, MvPolynomial.eval (fun k => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k) P
      * MvPolynomial.eval (fun k => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k) Q
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) with hI
  change I = 0
  -- Green(P,Q) RHS computes to λ_i * I.
  have hLi : (∫ ξ, gradInner (homExt (fun x => MvPolynomial.eval (fun i => x i) P))
                (homExt (fun x => MvPolynomial.eval (fun i => x i) Q))
                (ξ : EuclideanSpace ℝ (Fin (d + 1)))
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
            = sphericalEigenvalue d i * I :=
    calc ∫ ξ, gradInner (homExt (fun x => MvPolynomial.eval (fun i => x i) P))
              (homExt (fun x => MvPolynomial.eval (fun i => x i) Q))
              (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = - ∫ ξ, ⟪Δ (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
                  MvPolynomial.eval (fun i => x i) P))
              (ξ : EuclideanSpace ℝ (Fin (d + 1))),
              MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) Q⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := gPQ
      _ = - ∫ ξ, (-(sphericalEigenvalue d i))
              * (MvPolynomial.eval (fun k => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k) P
                  * MvPolynomial.eval (fun k => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k) Q)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
            congr 1
            apply integral_congr_ae
            filter_upwards with ξ
            rw [laplacian_homExt_harmonicPoly d i P hP hP'
                  (ξ : EuclideanSpace ℝ (Fin (d + 1))) ξ.2,
              RCLike.inner_apply', starRingEnd_apply, star_trivial]
            ring
      _ = sphericalEigenvalue d i * I := by
            rw [integral_const_mul, ← hI]; ring
  -- Green(Q,P) RHS computes to λ_j * I.
  have hLj : (∫ ξ, gradInner (homExt (fun x => MvPolynomial.eval (fun i => x i) Q))
                (homExt (fun x => MvPolynomial.eval (fun i => x i) P))
                (ξ : EuclideanSpace ℝ (Fin (d + 1)))
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
            = sphericalEigenvalue d j * I :=
    calc ∫ ξ, gradInner (homExt (fun x => MvPolynomial.eval (fun i => x i) Q))
              (homExt (fun x => MvPolynomial.eval (fun i => x i) P))
              (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = - ∫ ξ, ⟪Δ (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
                  MvPolynomial.eval (fun i => x i) Q))
              (ξ : EuclideanSpace ℝ (Fin (d + 1))),
              MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := gQP
      _ = - ∫ ξ, (-(sphericalEigenvalue d j))
              * (MvPolynomial.eval (fun k => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k) P
                  * MvPolynomial.eval (fun k => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k) Q)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
            congr 1
            apply integral_congr_ae
            filter_upwards with ξ
            rw [laplacian_homExt_harmonicPoly d j Q hQ hQ'
                  (ξ : EuclideanSpace ℝ (Fin (d + 1))) ξ.2,
              RCLike.inner_apply', starRingEnd_apply, star_trivial]
            ring
      _ = sphericalEigenvalue d j * I := by
            rw [integral_const_mul, ← hI]; ring
  -- Symmetry of gradInner gives λ_i I = λ_j I.
  have hkey : sphericalEigenvalue d i * I = sphericalEigenvalue d j * I := by
    rw [← hLi, ← hLj]
    apply integral_congr_ae
    filter_upwards with ξ
    exact gradInner_comm _ _ _
  -- Conclude: distinct degrees have distinct eigenvalues except on `S^0` with degrees `{0, 1}`.
  by_cases hlam : sphericalEigenvalue d i = sphericalEigenvalue d j
  · obtain ⟨hd0, hsum⟩ := sphericalEigenvalue_eq_imp d hij hlam
    subst hd0
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hcases with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · subst hi0; subst hj1
      obtain ⟨c, hc⟩ := evalPoly_homogeneous_zero_const 0 P hP
      obtain ⟨a, ha⟩ := evalPoly_homogeneous_one_linear 0 Q hQ
      have hrw : I = ∫ ξ, c * ⟪(ξ : EuclideanSpace ℝ (Fin (0 + 1))), a⟫
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (0 + 1)))) := by
        rw [hI]; apply integral_congr_ae; filter_upwards with ξ
        rw [hc, ha]
      rw [hrw, integral_const_mul, sphere_inner_mean_zero 0 a, mul_zero]
    · subst hi1; subst hj0
      obtain ⟨a, ha⟩ := evalPoly_homogeneous_one_linear 0 P hP
      obtain ⟨c, hc⟩ := evalPoly_homogeneous_zero_const 0 Q hQ
      have hrw : I = ∫ ξ, c * ⟪(ξ : EuclideanSpace ℝ (Fin (0 + 1))), a⟫
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (0 + 1)))) := by
        rw [hI]; apply integral_congr_ae; filter_upwards with ξ
        rw [hc, ha]; ring
      rw [hrw, integral_const_mul, sphere_inner_mean_zero 0 a, mul_zero]
  · have hfac : (sphericalEigenvalue d i - sphericalEigenvalue d j) * I = 0 := by
      rw [sub_mul]; linarith [hkey]
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hlam
    · exact h

/-- Spherical harmonics of distinct degrees are `L²`-orthogonal. -/
theorem sphericalHarmonic_orthogonalFamily (d : ℕ) :
    OrthogonalFamily ℝ (fun j => sphericalHarmonic d j)
      (fun j => (sphericalHarmonic d j).subtypeₗᵢ) := by
  -- Reduce to pairwise orthogonality of the spanning subspaces, then to the generators.
  refine orthogonalFamily_iff_pairwise.mpr fun i j hij => ?_
  refine Submodule.isOrtho_span.mpr fun u hu v hv => ?_
  -- Each generator is a.e. the restriction of a harmonic homogeneous polynomial.
  obtain ⟨P, hP, hP', huP⟩ := hu
  obtain ⟨Q, hQ, hQ', hvQ⟩ := hv
  -- The `L²` inner product is the integral of the product; harmonic degrees `i ≠ j` are orthogonal.
  rw [inner_eq_integral_of_aeeq u v huP hvQ]
  exact harmonicPoly_integral_orthogonal d hij P Q hP hP' hQ hQ'

/-- Polynomial restrictions separate the points of `S^d`. -/
theorem sphereRestrict_range_separatesPoints (d : ℕ) :
    ((sphereRestrict d).range).SeparatesPoints := by
  sorry

/-- The `L²` class of every polynomial restriction lies in the span of the spherical harmonics
(Fischer decomposition `P = H + |x|² Q` and `|x|² = 1` on `S^d`). -/
theorem sphereRestrict_toLp_mem_iSup (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        (sphereRestrict d P)
      ∈ ⨆ j, sphericalHarmonic d j := by
  sorry

/-- Completeness of spherical harmonics: their span is dense in `L²(S^d)`. -/
theorem sphericalHarmonic_iSup_dense (d : ℕ) :
    (⨆ j, sphericalHarmonic d j).topologicalClosure = ⊤ := by
  -- Stone–Weierstrass: the polynomial restrictions are dense in `C(S^d, ℝ)`.
  have hdense : ((sphereRestrict d).range).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (sphereRestrict_range_separatesPoints d)
  -- Reread the density as a statement about the underlying submodule.
  have hs : (((sphereRestrict d).range).toSubmodule).topologicalClosure = ⊤ := by
    rw [SetLike.ext'_iff] at hdense ⊢
    simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe,
      Subalgebra.topologicalClosure_coe, Algebra.coe_top, Subalgebra.coe_toSubmodule]
      using hdense
  -- `toLp` has dense range on the finite-measure compact sphere.
  have hT_dense : DenseRange
      (ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ) :=
    ContinuousMap.toLp_denseRange
      (𝕜 := ℝ) (E := ℝ) (μ := sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) (by simp)
  -- The image of a dense submodule under a map with dense range is dense.
  have hmap := hT_dense.topologicalClosure_map_submodule hs
  -- That image lands inside `⨆_j Π_j` (Fischer decomposition, via the child).
  have hle : (((sphereRestrict d).range).toSubmodule).map
        (ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ :
          _ →ₗ[ℝ] _)
      ≤ ⨆ j, sphericalHarmonic d j := by
    rw [Submodule.map_le_iff_le_comap]
    intro x hx
    rw [Subalgebra.mem_toSubmodule, AlgHom.mem_range] at hx
    obtain ⟨P, rfl⟩ := hx
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    exact sphereRestrict_toLp_mem_iSup d P
  -- Conclude by monotonicity of the topological closure.
  have hmono := Submodule.topologicalClosure_mono hle
  rw [hmap] at hmono
  exact top_le_iff.mp hmono

/-- Degree-0 spherical harmonics are the constants. -/
theorem sphericalHarmonic_zero_eq (d : ℕ) :
    sphericalHarmonic d 0
      = Submodule.span ℝ
          {(MeasureTheory.memLp_const (1 : ℝ)).toLp
            (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (1 : ℝ))} := by
  sorry

/-- Degree-1 spherical harmonics are the restrictions of linear forms `ξ ↦ ⟪ξ, a⟫`. -/
theorem sphericalHarmonic_one_eq (d : ℕ) :
    sphericalHarmonic d 1 =
      Submodule.span ℝ
        { φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) |
            ∃ a : EuclideanSpace ℝ (Fin (d + 1)),
              φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
                fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ } := by
  sorry

/-- `L²` Parseval on `S^d`: the component energies sum to `∫ g²`. -/
theorem sphere_l2_parseval (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j => harmonicComponentSq d j g)
      (∫ ξ, ‖g ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  -- `g|_{S^d}` is square integrable (continuity off `0` ⇒ `L²` on the compact sphere).
  have hf : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  -- Unfold the component energy as the squared norm of the orthogonal projection of `toLp g`.
  have hcomp : ∀ j, harmonicComponentSq d j g
      = ‖(sphericalHarmonic d j).orthogonalProjectionOnto (hf.toLp _)‖ ^ 2 := by
    intro j
    unfold harmonicComponentSq
    split_ifs with h
    · rfl
    · exact absurd hf h
  -- `∫ g² = ‖toLp g‖²`.
  have hval : (∫ ξ, ‖g ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ‖hf.toLp _‖ ^ 2 := (norm_sq_toLp_eq_integral hf).symm
  rw [hval]
  simp_rw [hcomp]
  -- Parseval for the orthogonal (orthogonality of distinct degrees) dense (completeness) family.
  exact hasSum_norm_sq_orthogonalProjectionOnto (sphericalHarmonic d)
    (sphericalHarmonic_orthogonalFamily d) (sphericalHarmonic_iSup_dense d) (hf.toLp _)

/-- Self-adjoint eigenvalue relation: the degree-`j` projection of `-Δ (homExt g)` restricted to
`S^d` is `λ_j` times the degree-`j` projection of `g`. -/
theorem sphere_dirichlet_eigencomponent (d j : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (hh : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => -Δ (homExt g) ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
    (hg2 : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    (sphericalHarmonic d j).orthogonalProjectionOnto (hh.toLp _)
      = sphericalEigenvalue d j •
          (sphericalHarmonic d j).orthogonalProjectionOnto (hg2.toLp _) := by
  -- Per-generator integral eigen-identity
  -- (Green / `gradInner` symmetry / Green / eigenvalue bridge).
  have pergen : ∀ (P : MvPolynomial (Fin (d + 1)) ℝ), P.IsHomogeneous j →
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0 →
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          (-Δ (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1))))
            * MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = sphericalEigenvalue d j
          * ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
              g (ξ : EuclideanSpace ℝ (Fin (d + 1)))
                * MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro P hP hΔ
    set Pf := fun x : EuclideanSpace ℝ (Fin (d + 1)) => MvPolynomial.eval (fun i => x i) P
      with hPf_def
    have hPf : ContDiffOn ℝ ∞ (homExt Pf) {0}ᶜ := contDiffOn_homExt_evalPoly d P
    have green1 := sphere_green_identity d g Pf hg hPf
    have green2 := sphere_green_identity d Pf g hPf hg
    have hcomm : (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          gradInner (homExt g) (homExt Pf) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            gradInner (homExt Pf) (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ξ => gradInner_comm _ _ _)
    have lhs : (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          (-Δ (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1))))
              * Pf (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
            gradInner (homExt g) (homExt Pf) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
      rw [green1, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [Real.inner_apply]; ring
    have rhs : (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
          gradInner (homExt Pf) (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = sphericalEigenvalue d j
          * ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
              g (ξ : EuclideanSpace ℝ (Fin (d + 1))) * Pf (ξ : EuclideanSpace ℝ (Fin (d + 1)))
                ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
      rw [green2, ← integral_neg, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [hPf_def, Real.inner_apply]
      rw [laplacian_homExt_harmonicPoly d j P hP hΔ (ξ : EuclideanSpace ℝ (Fin (d + 1))) ξ.2]
      ring
    rw [lhs, hcomm, rhs]
  -- Reduce the `L²`-inner identity `key` to `pergen` via `L2.inner_def` and `coeFn_toLp`.
  have key : ∀ (φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      (P : MvPolynomial (Fin (d + 1)) ℝ),
      P.IsHomogeneous j → (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0 →
      (φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
        fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P) →
      (⟪hh.toLp _, φ⟫ : ℝ) = sphericalEigenvalue d j * ⟪hg2.toLp _, φ⟫ := by
    intro φ P hP hΔ hae
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    have e1 : (fun a => ⟪(hh.toLp _ : Lp ℝ 2 _) a, φ a⟫)
        =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
        fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          (-Δ (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1))))
            * MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
      filter_upwards [hh.coeFn_toLp
        (f := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => -Δ (homExt g) ξ), hae]
        with a h1 h2
      rw [h1, h2, Real.inner_apply]
    have e2 : (fun a => ⟪(hg2.toLp _ : Lp ℝ 2 _) a, φ a⟫)
        =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
        fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          g (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            * MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
      filter_upwards [hg2.coeFn_toLp
        (f := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ), hae]
        with a h1 h2
      rw [h1, h2, Real.inner_apply]
    rw [integral_congr_ae e1, integral_congr_ae e2]
    exact pergen P hP hΔ
  -- Projection characterization: `xh − λ • xg ∈ Kᗮ` by `span_induction` over the generators.
  have hmem : hh.toLp _ - sphericalEigenvalue d j • hg2.toLp _ ∈ (sphericalHarmonic d j)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    rw [sphericalHarmonic] at hu
    induction hu using Submodule.span_induction with
    | mem φ hφ =>
        obtain ⟨P, hP, hΔ, hae⟩ := hφ
        rw [inner_sub_left, real_inner_smul_left, key φ P hP hΔ hae]
        ring
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  have hzero := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hmem
  rw [map_sub, map_smul, sub_eq_zero] at hzero
  exact hzero

/-- Dirichlet Parseval on `S^d`: `∑_j λ_j ‖Π_j g‖² = ∫ |∇ homExt g|²`. -/
theorem sphere_dirichlet_parseval (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j => sphericalEigenvalue d j * harmonicComponentSq d j g)
      (∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  -- `L²` membership of `g|_{S^d}` and of `(-Δ homExt g)|_{S^d}` (continuity off `0`).
  have hg2 : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  have hΔc : ContinuousOn (fun x => -Δ (homExt g) x)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (continuousOn_laplacian_of_contDiffOn hg isOpen_compl_singleton).neg
  have hh : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => -Δ (homExt g) (ξ : _)) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    memLp_sphere_of_continuousOn_homExt d (fun x => -Δ (homExt g) x)
      (continuousOn_homExt_of_continuousOn hΔc)
  -- Energy bridge: `∫ |∇ homExt g|² = ⟪toLp(-Δ homExt g), toLp g⟫` via extrinsic Green.
  have hgreen := sphere_green_identity d g g hg hg
  have hLHS : ∫ ξ, gradInner (homExt g) (homExt g) ξ
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    apply integral_congr_ae
    filter_upwards with ξ
    exact gradInner_self (homExt g) (ξ : _)
  have hbridge : ∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ⟪hh.toLp _, hg2.toLp _⟫ := by
    rw [← hLHS, hgreen, MeasureTheory.L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hh.coeFn_toLp, hg2.coeFn_toLp] with ξ hhξ hg2ξ
    rw [hhξ, hg2ξ, inner_neg_left]
  -- Polarized Parseval over the orthogonal, dense family of spherical-harmonic subspaces.
  have hpar := hasSum_inner_orthogonalProjectionOnto (fun j => sphericalHarmonic d j)
    (sphericalHarmonic_orthogonalFamily d) (sphericalHarmonic_iSup_dense d)
    (hh.toLp _) (hg2.toLp _)
  -- Each term is `λ_j ‖Π_j g‖²` by the self-adjoint eigenvalue relation.
  have hterm : ∀ j, ⟪(sphericalHarmonic d j).orthogonalProjectionOnto (hh.toLp _),
                     (sphericalHarmonic d j).orthogonalProjectionOnto (hg2.toLp _)⟫
      = sphericalEigenvalue d j * harmonicComponentSq d j g := by
    intro j
    have hval : harmonicComponentSq d j g
        = ‖(sphericalHarmonic d j).orthogonalProjectionOnto (hg2.toLp _)‖ ^ 2 := by
      unfold harmonicComponentSq
      split_ifs with h
      · rfl
      · exact absurd hg2 h
    rw [sphere_dirichlet_eigencomponent d j g hg hh hg2, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hval]
  simp only [hterm] at hpar
  rw [hbridge]
  exact hpar

/-- `Π₀ g = 0` when `∫ g = 0`. -/
theorem harmonicComponentSq_zero_eq_zero (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    harmonicComponentSq d 0 g = 0 := by
  -- `g|_{S^d}` is square integrable (continuity off `0` ⇒ `L²` on the compact sphere).
  have hf : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  -- Unfold the component energy as the squared norm of the degree-`0` projection of `toLp g`.
  have hcomp : harmonicComponentSq d 0 g
      = ‖(sphericalHarmonic d 0).orthogonalProjectionOnto (hf.toLp _)‖ ^ 2 := by
    unfold harmonicComponentSq
    split_ifs with h
    · rfl
    · exact absurd hf h
  -- `‖Π₀ (toLp g)‖² = 0 ⇔ Π₀ (toLp g) = 0 ⇔ toLp g ⊥ span{toLp 1} ⇔ ⟪toLp 1, toLp g⟫ = 0`.
  rw [hcomp, sq_eq_zero_iff, norm_eq_zero, Submodule.orthogonalProjectionOnto_eq_zero_iff,
      sphericalHarmonic_zero_eq, Submodule.mem_orthogonal_singleton_iff_inner_right,
      MeasureTheory.L2.inner_def, ← h0]
  -- The inner product against the constant `1` is `∫ g = 0`.
  apply integral_congr_ae
  have hw1 : (⇑((MeasureTheory.memLp_const
        (μ := sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) (p := 2) (1 : ℝ)).toLp
        (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (1 : ℝ))))
      =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))] fun _ => (1 : ℝ) :=
    MeasureTheory.MemLp.coeFn_toLp _
  filter_upwards [hw1, hf.coeFn_toLp] with ξ e1 e2
  simp only [e1, e2, RCLike.inner_apply, map_one, mul_one]

/-- `Π₁ g = 0` when `∫ ⟪ξ, a⟫ g = 0` for every `a`. -/
theorem harmonicComponentSq_one_eq_zero (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    harmonicComponentSq d 1 g = 0 := by
  -- `g|_{S^d}` is square integrable (continuity off `0` ⇒ `L²` on the compact sphere).
  have hf : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  -- Unfold the component energy as the squared norm of the degree-`1` projection of `toLp g`.
  have hcomp : harmonicComponentSq d 1 g
      = ‖(sphericalHarmonic d 1).orthogonalProjectionOnto (hf.toLp _)‖ ^ 2 := by
    unfold harmonicComponentSq
    split_ifs with h
    · rfl
    · exact absurd hf h
  -- `‖Π₁ (toLp g)‖² = 0 ⇔ Π₁ (toLp g) = 0 ⇔ toLp g ⊥ span{linear forms}`.
  rw [hcomp, sq_eq_zero_iff, norm_eq_zero, Submodule.orthogonalProjectionOnto_eq_zero_iff,
      sphericalHarmonic_one_eq, Submodule.mem_orthogonal]
  -- Reduce orthogonality to the span to orthogonality to each generating linear form.
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
      -- `u =ᵐ ⟪·, a⟫`, so `⟪u, toLp g⟫ = ∫ ⟪ξ, a⟫ • g ξ = 0` by `h1 a`.
      obtain ⟨a, ha⟩ := hu
      rw [MeasureTheory.L2.inner_def, ← h1 a]
      apply integral_congr_ae
      filter_upwards [ha, hf.coeFn_toLp] with ξ e1 e2
      rw [e1, e2, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  | zero => rw [inner_zero_left]
  | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
  | smul c x _ ih => rw [inner_smul_left, ih, mul_zero]

/-- Component energies are nonnegative. -/
theorem harmonicComponentSq_nonneg (d j : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    0 ≤ harmonicComponentSq d j g := by
  sorry

/-- `λ_j ≥ λ₂ = 2(d + 1)` for `j ≥ 2`. -/
theorem sphericalEigenvalue_ge (d : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    2 * ((d : ℝ) + 1) ≤ sphericalEigenvalue d j := by
  sorry

end HarmonicMap
