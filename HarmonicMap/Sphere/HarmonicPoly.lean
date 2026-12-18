module

public import HarmonicMap.Sphere.Parseval

/-!
# Harmonic polynomials and the spherical-harmonic spaces

Elements of `sphericalHarmonic d j` are restrictions of harmonic homogeneous polynomials of
degree `j`, and
`⟨x, e⟩ P = G + |x|² Q` for `P` harmonic (`main.tex` lines 328–339 and 586–592).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace ENNReal

@[expose] public section

namespace HarmonicMap

/-- A degree-`j` spherical harmonic is the restriction of one harmonic homogeneous polynomial. -/
theorem exists_harmonicPoly_of_mem {d j : ℕ}
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hφ : φ ∈ sphericalHarmonic d j) :
    ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.IsHomogeneous j ∧
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0 ∧
      φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
        fun ξ => MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
  -- `sphericalHarmonic d j` is the span of the set of classes a.e.-equal to a harmonic
  -- homogeneous degree-`j` polynomial; that set is already a submodule (homogeneity and
  -- harmonicity are linear conditions, and the restriction map is linear), so every element
  -- of the span is itself a.e.-equal to one harmonic homogeneous polynomial.
  rw [sphericalHarmonic] at hφ
  induction hφ using Submodule.span_induction with
  | mem x h => exact h
  | zero =>
    refine ⟨0, MvPolynomial.isHomogeneous_zero (Fin (d + 1)) ℝ j, ?_, ?_⟩
    · simp
    · refine (Lp.coeFn_zero ℝ 2 _).trans ?_
      filter_upwards with ξ
      simp
  | add x y hx hy ihx ihy =>
    obtain ⟨P, hPhom, hPlap, hPae⟩ := ihx
    obtain ⟨Q, hQhom, hQlap, hQae⟩ := ihy
    refine ⟨P + Q, hPhom.add hQhom, ?_, ?_⟩
    · simp only [map_add, Finset.sum_add_distrib, hPlap, hQlap, add_zero]
    · refine (Lp.coeFn_add x y).trans ?_
      filter_upwards [hPae, hQae] with ξ hξ hη
      rw [Pi.add_apply, hξ, hη, MvPolynomial.eval_add]
  | smul c x hx ihx =>
    obtain ⟨P, hPhom, hPlap, hPae⟩ := ihx
    refine ⟨c • P, ?_, ?_, ?_⟩
    · rw [MvPolynomial.smul_eq_C_mul]
      exact hPhom.C_mul c
    · have hsmul : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) (c • P)))
          = c • ∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.map_smul, Derivation.map_smul]
      rw [hsmul, hPlap, smul_zero]
    · refine (Lp.coeFn_smul c x).trans ?_
      filter_upwards [hPae] with ξ hξ
      rw [Pi.smul_apply, hξ, smul_eq_mul, MvPolynomial.smul_eq_C_mul,
        MvPolynomial.eval_mul, MvPolynomial.eval_C]

section InnerMulPoly
open MvPolynomial

-- The polynomial Laplacian helpers below are copied from `HarmonicMap/Sphere/Parseval.lean`
-- (project code; they are `private` there, so they are re-declared here). They in turn are adapted
-- and specialised to `ℝ` from TauCetiProject/TauCeti @ 0cbc0c7478bfe63a61e0380dde483d6e9017c1c2,
-- `RingTheory/MvPolynomial/Harmonic.lean` (Apache-2.0, the Tau Ceti contributors).

variable {σ : Type*} [Fintype σ]

/-- `r² = ∑ᵢ Xᵢ²`. -/
private noncomputable def mvNormSq (σ : Type*) [Fintype σ] : MvPolynomial σ ℝ := ∑ i, X i ^ 2

private theorem isHomogeneous_mvNormSq : (mvNormSq σ).IsHomogeneous 2 := by
  unfold mvNormSq
  exact IsHomogeneous.sum _ _ _ fun i _ => by
    simpa using IsHomogeneous.pow (isHomogeneous_X (R := ℝ) i) 2

private theorem pderiv_mvNormSq (i : σ) : pderiv i (mvNormSq σ) = 2 * X i := by
  classical
  simp [mvNormSq, pderiv_X, Pi.single_apply]

/-- `Δ p = ∑ᵢ ∂²p/∂Xᵢ²`, the Laplacian on polynomials. -/
private noncomputable def mvLaplacian (σ : Type*) [Fintype σ] :
    MvPolynomial σ ℝ →ₗ[ℝ] MvPolynomial σ ℝ :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

private theorem mvLaplacian_apply (p : MvPolynomial σ ℝ) :
    mvLaplacian σ p = ∑ i, pderiv i (pderiv i p) := by
  simp [mvLaplacian]

private theorem mvLaplacian_mul (p q : MvPolynomial σ ℝ) :
    mvLaplacian σ (p * q) =
      mvLaplacian σ p * q + 2 * ∑ i, pderiv i p * pderiv i q + p * mvLaplacian σ q := by
  simp only [mvLaplacian_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pderiv_mul, map_add]
  ring

private theorem mvLaplacian_eq_zero_of_isHomogeneous_le_one {p : MvPolynomial σ ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (hn : n ≤ 1) : mvLaplacian σ p = 0 := by
  rw [mvLaplacian_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : (pderiv i p).IsHomogeneous 0 := by
    simpa [Nat.sub_eq_zero_of_le hn] using IsHomogeneous.pderiv hp
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
  rw [h, pderiv_C]

private theorem mvLaplacian_normSq :
    mvLaplacian σ (mvNormSq σ) = 2 * (Fintype.card σ : MvPolynomial σ ℝ) := by
  have h2 (i : σ) : pderiv i (2 : MvPolynomial σ ℝ) = 0 := by
    simpa using (pderiv i).map_natCast 2
  simp [mvLaplacian_apply, pderiv_mvNormSq, pderiv_X_self, h2, mul_comm]

private theorem mvLaplacian_normSq_mul {q : MvPolynomial σ ℝ} {e : ℕ}
    (hq : q.IsHomogeneous e) :
    mvLaplacian σ (mvNormSq σ * q) =
      mvNormSq σ * mvLaplacian σ q + (2 * Fintype.card σ + 4 * e) • q := by
  have euler := IsHomogeneous.sum_X_mul_pderiv hq
  rw [mvLaplacian_mul, mvLaplacian_normSq]
  simp only [pderiv_mvNormSq, mul_assoc, ← Finset.mul_sum, euler]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The polynomial Laplacian commutes with each partial derivative. -/
private theorem mvLaplacian_pderiv (i : σ) (p : MvPolynomial σ ℝ) :
    mvLaplacian σ (pderiv i p) = pderiv i (mvLaplacian σ p) := by
  simp only [mvLaplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_comm i k, pderiv_comm i k]

/-- Core construction for `exists_inner_mul_harmonicPoly`: with
`Q = (2l + d + 1)⁻¹ ∂_e P`, `G = ⟨·, e⟩ P - |x|² Q`. -/
private theorem exists_inner_mul_harmonicPoly_core {d l : ℕ}
    (e : EuclideanSpace ℝ (Fin (d + 1)))
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous (l + 1))
    (hP' : (∑ i, (pderiv i) ((pderiv i) P)) = 0) :
    ∃ G Q : MvPolynomial (Fin (d + 1)) ℝ, G.IsHomogeneous (l + 2) ∧
      (∑ i, (pderiv i) ((pderiv i) G)) = 0 ∧ Q.IsHomogeneous l ∧
      (∑ i, (pderiv i) ((pderiv i) Q)) = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ⟪x, e⟫ * eval (fun i => x i) P
          = eval (fun i => x i) G + ‖x‖ ^ 2 * eval (fun i => x i) Q := by
  classical
  set k : ℝ := 2 * (l : ℝ) + d + 1 with hk
  have hk0 : k ≠ 0 := by
    have hpos : (0 : ℝ) < k := by rw [hk]; positivity
    exact hpos.ne'
  set De : MvPolynomial (Fin (d + 1)) ℝ := ∑ i, C (e i) * pderiv i P with hDe
  set L : MvPolynomial (Fin (d + 1)) ℝ := ∑ i, C (e i) * X i with hL
  set Q : MvPolynomial (Fin (d + 1)) ℝ := k⁻¹ • De with hQdef
  -- The Laplacian of `P` vanishes.
  have hPLap : mvLaplacian (Fin (d + 1)) P = 0 := by rw [mvLaplacian_apply]; exact hP'
  -- `∂_e P` is homogeneous of degree `l` and harmonic.
  have hDeHom : De.IsHomogeneous l := by
    rw [hDe]
    refine IsHomogeneous.sum _ _ _ fun i _ => ?_
    have hpd : (pderiv i P).IsHomogeneous l := by
      simpa using IsHomogeneous.pderiv (i := i) hP
    exact hpd.C_mul (e i)
  have hDeLap : mvLaplacian (Fin (d + 1)) De = 0 := by
    rw [hDe, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← smul_eq_C_mul, map_smul, mvLaplacian_pderiv, hPLap, map_zero, smul_zero]
  -- `L` represents `x ↦ ⟨x, e⟩`; it is homogeneous of degree `1` and harmonic.
  have hLHom : L.IsHomogeneous 1 := by
    rw [hL]
    exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (e i) i
  have hLLap : mvLaplacian (Fin (d + 1)) L = 0 :=
    mvLaplacian_eq_zero_of_isHomogeneous_le_one hLHom le_rfl
  have hpderivL : ∀ i, pderiv i L = C (e i) := by
    intro i
    rw [hL, map_sum]
    have hoff : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))), j ≠ i →
        pderiv i (C (e j) * X j) = 0 := by
      intro j _ hji
      rw [pderiv_C_mul, pderiv_X_of_ne hji, mul_zero]
    rw [Finset.sum_eq_single i hoff (fun h => absurd (Finset.mem_univ i) h),
      pderiv_C_mul, pderiv_X_self, mul_one]
  -- `Q = k⁻¹ ∂_e P` is homogeneous of degree `l` and harmonic.
  have hQHom : Q.IsHomogeneous l := by
    rw [hQdef, smul_eq_C_mul]; exact hDeHom.C_mul _
  have hQLap : mvLaplacian (Fin (d + 1)) Q = 0 := by
    rw [hQdef, map_smul, hDeLap, smul_zero]
  -- `Δ (L * P) = 2 ∂_e P`.
  have hLP : mvLaplacian (Fin (d + 1)) (L * P) = 2 * De := by
    have hsum : (∑ i, pderiv i L * pderiv i P) = De := by
      rw [hDe]; exact Finset.sum_congr rfl fun i _ => by rw [hpderivL i]
    rw [mvLaplacian_mul, hLLap, hPLap, zero_mul, mul_zero, add_zero, zero_add, hsum]
  -- `Δ (|x|² Q) = (2(d + 1) + 4l) Q`.
  have hNQ : mvLaplacian (Fin (d + 1)) (mvNormSq (Fin (d + 1)) * Q)
      = (2 * (d + 1) + 4 * l) • Q := by
    rw [mvLaplacian_normSq_mul hQHom, hQLap, mul_zero, zero_add, Fintype.card_fin]
  -- The two coefficients agree because `2(d + 1) + 4l = 2(2l + d + 1) = 2k`.
  have hscal : ((2 * (d + 1) + 4 * l : ℕ) : ℝ) * k⁻¹ = 2 := by
    have hNk : ((2 * (d + 1) + 4 * l : ℕ) : ℝ) = 2 * k := by rw [hk]; push_cast; ring
    rw [hNk, mul_assoc, mul_inv_cancel₀ hk0, mul_one]
  have hC2 : (C (2 : ℝ) : MvPolynomial (Fin (d + 1)) ℝ) = 2 := _root_.map_ofNat C 2
  have key : (2 * (d + 1) + 4 * l) • Q = 2 * De := by
    rw [hQdef, nsmul_eq_mul, smul_eq_C_mul, ← mul_assoc, ← C_eq_natCast, ← C_mul, hscal, hC2]
  refine ⟨L * P - mvNormSq (Fin (d + 1)) * Q, Q, ?_, ?_, hQHom, ?_, ?_⟩
  · -- `G` is homogeneous of degree `l + 2`.
    have hLP_hom : (L * P).IsHomogeneous (l + 2) := by
      have h := hLHom.mul hP
      rwa [show 1 + (l + 1) = l + 2 from by omega] at h
    have hNQ_hom : (mvNormSq (Fin (d + 1)) * Q).IsHomogeneous (l + 2) := by
      have h := (isHomogeneous_mvNormSq (σ := Fin (d + 1))).mul hQHom
      rwa [show 2 + l = l + 2 from by omega] at h
    exact (mem_homogeneousSubmodule _ _).1 (Submodule.sub_mem _
      ((mem_homogeneousSubmodule _ _).2 hLP_hom)
      ((mem_homogeneousSubmodule _ _).2 hNQ_hom))
  · -- `G` is harmonic: `Δ G = 2 ∂_e P - (2(d + 1) + 4l) Q = 0`.
    rw [← mvLaplacian_apply, map_sub, hLP, hNQ, key, sub_self]
  · -- `Q` is harmonic.
    rw [← mvLaplacian_apply]; exact hQLap
  · -- The pointwise identity `⟨x, e⟩ P = G + |x|² Q`.
    intro x
    have hL_eval : eval (fun i => x i) L = ⟪x, e⟫ := by
      rw [hL]
      simp only [PiLp.inner_apply, eval_sum, eval_mul, eval_C, eval_X, Real.inner_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hNorm_eval : eval (fun i => x i) (mvNormSq (Fin (d + 1))) = ‖x‖ ^ 2 := by
      have heval : eval (fun i => x i) (mvNormSq (Fin (d + 1))) = ∑ i, (x i) ^ 2 := by
        simp [mvNormSq, eval_X]
      rw [heval]; exact (EuclideanSpace.real_norm_sq_eq x).symm
    rw [map_sub, eval_mul, eval_mul, hL_eval, hNorm_eval]; ring

end InnerMulPoly

/-- `⟨x, e⟩ P = G + |x|² Q` with `G`, `Q` harmonic of degrees `l + 2`, `l`, for `P` harmonic of
degree `l + 1` (`main.tex` lines 328–339 and 586–592). -/
theorem exists_inner_mul_harmonicPoly {d l : ℕ} (e : EuclideanSpace ℝ (Fin (d + 1)))
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous (l + 1))
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) :
    ∃ G Q : MvPolynomial (Fin (d + 1)) ℝ, G.IsHomogeneous (l + 2) ∧
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) G)) = 0 ∧ Q.IsHomogeneous l ∧
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) Q)) = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ⟪x, e⟫ * MvPolynomial.eval (fun i => x i) P
          = MvPolynomial.eval (fun i => x i) G + ‖x‖ ^ 2 * MvPolynomial.eval (fun i => x i) Q := by
  exact exists_inner_mul_harmonicPoly_core e hP hP'

/-- Evaluating `sphereRestrict d P` at `ξ` gives `eval (ξ ·) P`. -/
private theorem sphereRestrict_apply_eq_eval (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ)
    (ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (sphereRestrict d P) ξ
      = MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
  have h : (ContinuousMap.evalAlgHom ℝ ℝ ξ).comp (sphereRestrict d)
      = MvPolynomial.aeval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) := by
    rw [sphereRestrict, MvPolynomial.comp_aeval]
    congr 1
  have h2 := DFunLike.congr_fun h P
  simp only [AlgHom.comp_apply, ContinuousMap.evalAlgHom_apply] at h2
  rw [h2, ← MvPolynomial.aeval_eq_eval]

/-- The restriction of a harmonic homogeneous polynomial of degree `j`, as an element of
`sphericalHarmonic d j`. -/
theorem exists_mem_of_harmonicPoly {d j : ℕ} {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P.IsHomogeneous j)
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) :
    ∃ φ ∈ sphericalHarmonic d j, φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
  -- The witness: the `L²` class of the continuous restriction of `P` to the sphere.
  have hae : (ContinuousMap.toLp (E := ℝ) 2
          (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ (sphereRestrict d P) :
        Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
        fun ξ => MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
    filter_upwards [ContinuousMap.coeFn_toLp
      (E := ℝ) (p := 2) (μ := sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) (𝕜 := ℝ)
      (sphereRestrict d P)] with ξ hξ
    rw [hξ]
    exact sphereRestrict_apply_eq_eval d P ξ
  -- It lies in the generating set of `sphericalHarmonic d j`, hence in the span.
  refine ⟨_, ?_, hae⟩
  rw [sphericalHarmonic]
  exact Submodule.subset_span ⟨P, hP, hP', hae⟩

end HarmonicMap
