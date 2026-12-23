module

public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.Calculus.EvalPoly
public import HarmonicMap.Calculus.LinearHomExt
public import HarmonicMap.Sphere.Ladder
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Sphere.LadderPolar
public import HarmonicMap.Sphere.Parseval
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The operator `𝒯` by degrees

`main.tex` (E.A4), for every `d`; shared with Part III. On fields of degree `j ≥ 1` the form of `𝒯`
lies between `-j` and `j + d - 1`.

The paper finds the eigenvalues of `𝒯` from its divergence and its contraction with `ξ`. Here the
form is written with the operators `φ ↦ Π_{j±1}(ξ_b φ)` (`degreeStep`): the ladder identity,
polarized in `φ` and in the coordinate, gives the exact contribution of each degree
(`vector_ladder`), and the two bounds are the Cauchy–Schwarz inequality for the arrays
`Π_{j∓1}(ξ_b U_i)`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {d : ℕ}

/-! ### Rotations -/

/-- `Π_j g` has degree `j`. -/
theorem harmonicProj_mem (d j : ℕ) (g : sphere (0 : 𝔼 d) 1 → ℝ) :
    harmonicProj d j g ∈ sphericalHarmonic d j := by
  unfold harmonicProj
  split_ifs
  · exact Submodule.starProjection_apply_mem _ _
  · exact Submodule.zero_mem _

/-- The densities `f (ξ_i ∂_b - ξ_b ∂_i) g` are integrable. -/
theorem integrable_mul_angularDeriv (i b : Fin (d + 1)) {f g : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => f ξ * angularDeriv i b g ξ)
      (sphereMeasure (𝔼 d)) := by
  have hc : ∀ j : Fin (d + 1), ContinuousOn (fun x : 𝔼 d => x j) {0}ᶜ := fun j =>
    (EuclideanSpace.proj j : (𝔼 d) →L[ℝ] ℝ).continuous.continuousOn
  have hD : ∀ v : 𝔼 d, ContinuousOn (fun x => fderiv ℝ (homExt g) x v) {0}ᶜ := fun v =>
    (hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by exact_mod_cast le_top)).clm_apply
      continuousOn_const
  refine (integrable_sphere_of_continuousOn d (fun x => homExt f x * angularDeriv i b g x)
    (hf.continuousOn.mul (((hc i).mul (hD _)).sub ((hc b).mul (hD _))))).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hξ : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  simp [homExt, hξ]

/-- Rotations are skew-symmetric on `L²(S^d)`. -/
theorem integral_mul_angularDeriv (i b : Fin (d + 1)) {f g : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, f ξ * angularDeriv i b g ξ ∂(sphereMeasure (𝔼 d))
      = -∫ ξ, angularDeriv i b f ξ * g ξ ∂(sphereMeasure (𝔼 d)) := by
  -- `∫ (ξ_i ∂_b - ξ_b ∂_i) (f g) = 0`
  have hx : ∀ a : Fin (d + 1), ContDiffOn ℝ ∞ (homExt fun x : 𝔼 d => x a) {0}ᶜ := fun a =>
    contDiffOn_homExt_clm (EuclideanSpace.proj a : (𝔼 d) →L[ℝ] ℝ)
  have key : ∀ a c : Fin (d + 1), Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
        fderiv ℝ (homExt fun x => x a * (f x * g x)) ξ (EuclideanSpace.single c 1))
        (sphereMeasure (𝔼 d)) ∧
      ∫ ξ, fderiv ℝ (homExt fun x => x a * (f x * g x)) ξ (EuclideanSpace.single c 1)
        ∂(sphereMeasure (𝔼 d))
      = d * ∫ ξ, (ξ : 𝔼 d) c * ((ξ : 𝔼 d) a * (f ξ * g ξ)) ∂(sphereMeasure (𝔼 d)) := fun a c => by
    have hs : ContDiffOn ℝ ∞ (homExt fun x => x a * (f x * g x)) {0}ᶜ := (hx a).mul (hf.mul hg)
    refine ⟨integrable_sphere_of_continuousOn d _
      ((hs.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
        (by exact_mod_cast le_top)).clm_apply continuousOn_const), ?_⟩
    rw [sphere_integral_fderiv_homExt_apply hs]
    simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hd : ∀ (ξ : sphere (0 : 𝔼 d) 1),
      fderiv ℝ (homExt fun x => x i * (f x * g x)) ξ (EuclideanSpace.single b 1)
        - fderiv ℝ (homExt fun x => x b * (f x * g x)) ξ (EuclideanSpace.single i 1)
      = f ξ * angularDeriv i b g ξ + angularDeriv i b f ξ * g ξ := fun ξ => by
    have hξn : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hξ0 : (ξ : 𝔼 d) ≠ 0 := by intro h0; simp [h0] at hξn
    have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds (ξ : 𝔼 d) := isOpen_compl_singleton.mem_nhds hξ0
    have h2 := ((hf.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
    have h3 := ((hg.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
    have hvF : homExt f ξ = f ξ := by simp [homExt, hξn]
    have hvG : homExt g ξ = g ξ := by simp [homExt, hξn]
    have hvx : ∀ a : Fin (d + 1), homExt (fun x : 𝔼 d => x a) ξ = (ξ : 𝔼 d) a := fun a => by
      simp [homExt, hξn]
    have hdx : ∀ (a : Fin (d + 1)) (v : 𝔼 d), fderiv ℝ (homExt fun x : 𝔼 d => x a) ξ v
        = v a - ⟪(ξ : 𝔼 d), v⟫ * (ξ : 𝔼 d) a := fun a v => by
      have := conformalField_clm (EuclideanSpace.proj a : (𝔼 d) →L[ℝ] ℝ) v ξ.2
      exact this
    have h : ∀ (a : Fin (d + 1)) (v : 𝔼 d), fderiv ℝ (homExt fun x => x a * (f x * g x)) ξ v
        = (ξ : 𝔼 d) a * (f ξ * fderiv ℝ (homExt g) ξ v + g ξ * fderiv ℝ (homExt f) ξ v)
          + f ξ * g ξ * (v a - ⟪(ξ : 𝔼 d), v⟫ * (ξ : 𝔼 d) a) := fun a v => by
      have h1 := (((hx a).contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
      refine (congrArg (fun T => T v) (h1.fun_mul (h2.fun_mul h3)).fderiv).trans ?_
      simp only [hvF, hvG, hvx, add_apply, smul_apply, smul_eq_mul, hdx]
    rw [h, h]
    have hs : ∀ a c : Fin (d + 1), (EuclideanSpace.single c (1 : ℝ) : 𝔼 d) a
        = if a = c then 1 else 0 := fun a c => by simp
    simp only [angularDeriv, EuclideanSpace.inner_single_right, conj_trivial, one_mul, hs]
    by_cases hib : i = b
    · subst hib; ring
    · simp only [hib, Ne.symm hib, ite_false]; ring
  have h0 : ∫ ξ, (f ξ * angularDeriv i b g ξ + angularDeriv i b f ξ * g ξ)
      ∂(sphereMeasure (𝔼 d)) = 0 := by
    simp only [← hd]
    rw [integral_sub (key i b).1 (key b i).1, (key i b).2, (key b i).2, ← mul_sub,
      ← sub_self (∫ ξ, (ξ : 𝔼 d) b * ((ξ : 𝔼 d) i * (f ξ * g ξ)) ∂(sphereMeasure (𝔼 d))),
      sub_self, ← mul_zero (d : ℝ)]
    congr 1
    rw [sub_eq_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  have hi := integrable_mul_angularDeriv i b hf hg
  have hi2 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => angularDeriv i b f ξ * g ξ)
      (sphereMeasure (𝔼 d)) :=
    (integrable_mul_angularDeriv i b hg hf).congr
      (Filter.Eventually.of_forall fun ξ => mul_comm _ _)
  rw [integral_add hi hi2] at h0
  linarith

/-- `(ξ_i ∂_b - ξ_b ∂_i) P` is a harmonic homogeneous polynomial of the same degree, and it is
`angularDeriv i b P` on the sphere. -/
theorem angularDeriv_harmonicPoly {j : ℕ} (i b : Fin (d + 1)) {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P.IsHomogeneous j)
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) :
    (MvPolynomial.X i * MvPolynomial.pderiv b P - MvPolynomial.X b * MvPolynomial.pderiv i P :
        MvPolynomial (Fin (d + 1)) ℝ).IsHomogeneous j ∧
      (∑ l, (MvPolynomial.pderiv l) ((MvPolynomial.pderiv l)
        (MvPolynomial.X i * MvPolynomial.pderiv b P
          - MvPolynomial.X b * MvPolynomial.pderiv i P))) = 0 ∧
      ∀ ξ ∈ sphere (0 : 𝔼 d) 1,
        angularDeriv i b (fun x => MvPolynomial.eval (fun i => x i) P) ξ
          = MvPolynomial.eval (fun i => ξ i) (MvPolynomial.X i * MvPolynomial.pderiv b P
            - MvPolynomial.X b * MvPolynomial.pderiv i P) := by
  refine ⟨?_, ?_, ?_⟩
  · rcases j with _ | j
    · have h0 : ∀ c, MvPolynomial.pderiv c P = 0 := fun c => by
        rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP.totalDegree_le),
          MvPolynomial.pderiv_C]
      simp only [h0, mul_zero, sub_self]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · have h : ∀ a c : Fin (d + 1), (MvPolynomial.X a * MvPolynomial.pderiv c P :
          MvPolynomial (Fin (d + 1)) ℝ).IsHomogeneous (j + 1) := fun a c => by
        have h1 := (MvPolynomial.isHomogeneous_X ℝ a).mul (hP.pderiv (i := c))
        have h2 : 1 + (j + 1 - 1) = j + 1 := by omega
        exact h2 ▸ h1
      exact (h i b).sub (h b i)
  · simp only [map_sub, Finset.sum_sub_distrib, laplacian_X_mul _ (laplacian_pderiv _ hP')]
    rw [MvPolynomial.pderiv_comm i b, sub_self]
  · intro ξ hξ
    have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
    have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
    have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
    -- the degree-`0` extension is `P` composed with the normalization
    have hN := (((contDiffOn_homExt_clm (ContinuousLinearMap.id ℝ (𝔼 d))).contDiffAt
      hopen).differentiableAt (by simp)).hasFDerivAt
    have hvN : homExt (fun ζ => ContinuousLinearMap.id ℝ (𝔼 d) ζ) ξ = ξ := by simp [homExt, hξn]
    have hD : ∀ c : Fin (d + 1),
        fderiv ℝ (homExt fun x : 𝔼 d => MvPolynomial.eval (fun i => x i) P) ξ
          (EuclideanSpace.single c 1)
        = MvPolynomial.eval (fun i => ξ i) (MvPolynomial.pderiv c P)
          - ξ c * ∑ a, MvPolynomial.eval (fun i => ξ i) (MvPolynomial.pderiv a P) * ξ a :=
      fun c => by
        have h1 := (hvN.symm ▸ hasFDerivAt_evalPoly P ξ : HasFDerivAt _ _
          (homExt (fun ζ => ContinuousLinearMap.id ℝ (𝔼 d) ζ) ξ)).comp ξ hN
        refine (congrArg (fun T => T (EuclideanSpace.single c 1)) h1.fderiv).trans ?_
        have h2 : fderiv ℝ (homExt fun ζ => ContinuousLinearMap.id ℝ (𝔼 d) ζ) ξ
            (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 - ξ c • ξ := by
          have h3 := conformalField_clm (ContinuousLinearMap.id ℝ (𝔼 d))
            (EuclideanSpace.single c 1) hξ
          rw [EuclideanSpace.inner_single_right] at h3
          simpa [conformalField] using h3
        have hF : ∀ w : 𝔼 d, (∑ a, MvPolynomial.eval (fun i => ξ i) (MvPolynomial.pderiv a P)
            • (EuclideanSpace.proj a : (𝔼 d) →L[ℝ] ℝ)) w
            = ∑ a, MvPolynomial.eval (fun i => ξ i) (MvPolynomial.pderiv a P) * w a := fun w => by
          simp only [sum_apply, smul_apply, smul_eq_mul]
          rfl
        have h4 : ∀ a, (EuclideanSpace.single c (1 : ℝ) - ξ c • ξ : 𝔼 d) a
            = (if a = c then 1 else 0) - ξ c * ξ a := fun a => by
          simp
        rw [ContinuousLinearMap.comp_apply, h2, hvN, hF]
        simp only [h4, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
    simp only [angularDeriv, hD, map_sub, map_mul, MvPolynomial.eval_X]
    ring

/-- The lower part of `ξ_b φ` is `∂_b P / (2 l + d + 1)`, for `φ` of degree `l + 1` with
polynomial `P`. -/
theorem degreeStep_ae_eq_pderiv {l : ℕ} (b : Fin (d + 1)) {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P.IsHomogeneous (l + 1))
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) {φ : 𝓛 d}
    (hφ : φ =ᵐ[sphereMeasure (𝔼 d)] fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P) :
    (fun ξ => (2 * (l : ℝ) + d + 1) * degreeStep d l b φ ξ) =ᵐ[sphereMeasure (𝔼 d)]
      fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) (MvPolynomial.pderiv b P) := by
  obtain ⟨G, Q, hG, hG', hQ, hQ', hGQ⟩ :=
    exists_inner_mul_harmonicPoly (EuclideanSpace.single b 1 : 𝔼 d) hP hP'
  -- the identity `X_b P = G + |X|² Q` of polynomials, and its Laplacian
  have hpoly : MvPolynomial.X b * P
      = G + (∑ i, MvPolynomial.X i * MvPolynomial.X i) * Q := by
    refine MvPolynomial.funext fun x => ?_
    have h := hGQ (WithLp.toLp 2 x)
    rw [EuclideanSpace.inner_single_right, EuclideanSpace.real_norm_sq_eq] at h
    simpa [pow_two] using h
  have hlap : MvPolynomial.pderiv b P
      = (2 * (l : MvPolynomial (Fin (d + 1)) ℝ) + (d : MvPolynomial (Fin (d + 1)) ℝ) + 1) * Q := by
    have h := laplacian_X_mul b hP'
    rw [hpoly] at h
    simp only [map_add, Finset.sum_add_distrib, hG', zero_add] at h
    rw [laplacian_normSq_mul hQ hQ'] at h
    exact (mul_left_cancel₀ two_ne_zero h).symm
  -- the projection onto degree `l`
  obtain ⟨γ, hγm, hγ⟩ := exists_mem_of_harmonicPoly hG hG'
  obtain ⟨θ, hθm, hθ⟩ := exists_mem_of_harmonicPoly hQ hQ'
  have hstep : degreeStep d l b φ = θ := by
    have h1 : sphereMul d (EuclideanSpace.single b 1) φ = θ + γ := by
      refine Lp.ext ?_
      filter_upwards [coeFn_sphereMul d (EuclideanSpace.single b 1) φ, hφ, hγ, hθ,
        Lp.coeFn_add θ γ] with ξ h1 h2 h3 h4 h5
      rw [h1, h2, h5, Pi.add_apply, h3, h4, hGQ, mem_sphere_zero_iff_norm.mp ξ.2]
      ring
    exact (congrArg _ h1).trans (starProjection_add_of_orthogonal
      ((sphere_harmonicLadder (d := d) (e := EuclideanSpace.single (0 : Fin (d + 1)) 1)
        (by simp)).orthogonal l (l + 2) (by omega)) hθm hγm)
  rw [hstep]
  filter_upwards [hθ] with ξ h1
  rw [h1, hlap]
  simp

/-- `⟨φ, Π_j g⟩ = ∫ P g` for `φ` of degree `j` with polynomial `P`. -/
theorem inner_harmonicProj_eq_integral {j : ℕ} {P : MvPolynomial (Fin (d + 1)) ℝ} {φ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d j)
    (hP : φ =ᵐ[sphereMeasure (𝔼 d)] fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P)
    {g : sphere (0 : 𝔼 d) 1 → ℝ} (hg : MemLp g 2 (sphereMeasure (𝔼 d))) :
    ⟪φ, harmonicProj d j g⟫
      = ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * g ξ ∂(sphereMeasure (𝔼 d)) := by
  have h1 : harmonicProj d j g = (sphericalHarmonic d j).starProjection (hg.toLp g) := by
    unfold harmonicProj; rw [dite_eq_left hg]
  rw [h1, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hφ]
  exact inner_eq_integral_of_aeeq _ _ hP hg.coeFn_toLp

/-- `(ξ_i ∂_b - ξ_b ∂_i) g` is square integrable on the sphere. -/
theorem memLp_angularDeriv (i b : Fin (d + 1)) {g : (𝔼 d) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => angularDeriv i b g ξ) 2 (sphereMeasure (𝔼 d)) := by
  have hc : ∀ j : Fin (d + 1), ContinuousOn (fun x : 𝔼 d => x j) {0}ᶜ := fun j =>
    (EuclideanSpace.proj j : (𝔼 d) →L[ℝ] ℝ).continuous.continuousOn
  have hD : ∀ v : 𝔼 d, ContinuousOn (fun x => fderiv ℝ (homExt g) x v) {0}ᶜ := fun v =>
    (hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by exact_mod_cast le_top)).clm_apply
      continuousOn_const
  have hC : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => angularDeriv i b g ξ :=
    (((hc i).mul (hD _)).sub ((hc b).mul (hD _))).comp_continuous continuous_subtype_val
      fun ξ => by
        have := mem_sphere_zero_iff_norm.mp ξ.2
        intro h0; simp only [Set.mem_singleton_iff] at h0; simp [h0] at this
  have : CompactSpace (sphere (0 : 𝔼 d) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact (hC.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- The degree-`j` part of the pairing of `f` with a rotation of `g`, through the polynomials `P, Q`
of the degree-`j` parts of `f` and `g`. -/
theorem inner_harmonicProj_angularDeriv_poly {j : ℕ} (i b : Fin (d + 1)) {g : (𝔼 d) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) {F : 𝓛 d} (hF : F ∈ sphericalHarmonic d j)
    {P Q : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous j)
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0)
    (hPF : F =ᵐ[sphereMeasure (𝔼 d)] fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P)
    (hQG : harmonicProj d j (fun ξ => g ξ) =ᵐ[sphereMeasure (𝔼 d)]
      fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) Q) :
    ⟪F, harmonicProj d j (fun ξ => angularDeriv i b g ξ)⟫
      = ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P
        * angularDeriv i b (fun x => MvPolynomial.eval (fun i => x i) Q) ξ
          ∂(sphereMeasure (𝔼 d)) := by
  obtain ⟨hR, hR', hPR⟩ := angularDeriv_harmonicPoly i b hP hP'
  obtain ⟨ρ, hρm, hρ⟩ := exists_mem_of_harmonicPoly hR hR'
  have hg2 : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => g ξ) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d g hg.continuousOn
  -- move the rotation to `P`, project `g`, and move it back
  rw [inner_harmonicProj_eq_integral hF hPF (memLp_angularDeriv i b hg),
    integral_mul_angularDeriv i b (contDiffOn_homExt_evalPoly d P) hg,
    integral_mul_angularDeriv i b (contDiffOn_homExt_evalPoly d P)
      (contDiffOn_homExt_evalPoly d Q)]
  congr 1
  refine (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans
    (((inner_harmonicProj_eq_integral hρm hρ hg2).symm.trans
      (inner_eq_integral_of_aeeq ρ _ hρ hQG)).trans
        (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)))
  · simp only [hPR ξ ξ.2]
  · simp only [hPR ξ ξ.2]

/-- `⟨Π_l ξ_a φ, ψ⟩ = ⟨φ, ξ_a ψ⟩` for `ψ` of degree `l`. -/
theorem inner_degreeStep_left {l : ℕ} (a : Fin (d + 1)) (φ : 𝓛 d) {ψ : 𝓛 d}
    (hψ : ψ ∈ sphericalHarmonic d l) :
    ⟪degreeStep d l a φ, ψ⟫ = ⟪φ, sphereMul d (EuclideanSpace.single a 1) ψ⟫ := by
  rw [← sphereMul_symm]
  have h := Submodule.inner_starProjection_left_eq_right (sphericalHarmonic d l)
    (sphereMul d (EuclideanSpace.single a 1) φ) ψ
  rw [Submodule.starProjection_eq_self_iff.mpr hψ] at h
  exact h

/-- `Π_l ξ_a φ` has degree `l`. -/
theorem degreeStep_mem (l : ℕ) (a : Fin (d + 1)) (φ : 𝓛 d) :
    degreeStep d l a φ ∈ sphericalHarmonic d l := by
  rw [degreeStep, ContinuousLinearMap.comp_apply]
  exact Submodule.starProjection_apply_mem (sphericalHarmonic d l) _

/-- `(2l + d + 1) ⟨Π_l ξ_a F, Π_l ξ_c G⟩ = ∫ P ξ_a ∂_c Q` for `F, G` of degree `l + 1` with
polynomials `P, Q`. -/
theorem inner_degreeStep_eq_integral {l : ℕ} (a c : Fin (d + 1)) {F G : 𝓛 d}
    {P Q : MvPolynomial (Fin (d + 1)) ℝ} (hQ : Q.IsHomogeneous (l + 1))
    (hQ' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) Q)) = 0)
    (hPF : F =ᵐ[sphereMeasure (𝔼 d)] fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P)
    (hQG : G =ᵐ[sphereMeasure (𝔼 d)] fun ξ => MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) Q) :
    (2 * (l : ℝ) + d + 1) * ⟪degreeStep d l a F, degreeStep d l c G⟫
      = ∫ ξ, MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * ((ξ : 𝔼 d) a
        * MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) (MvPolynomial.pderiv c Q))
          ∂(sphereMeasure (𝔼 d)) := by
  rw [inner_degreeStep_left a F (degreeStep_mem l c G), ← real_inner_smul_right, ← map_smul]
  refine inner_eq_integral_of_aeeq _ _ hPF ?_
  filter_upwards [coeFn_sphereMul d (EuclideanSpace.single a 1)
    ((2 * (l : ℝ) + d + 1) • degreeStep d l c G), degreeStep_ae_eq_pderiv c hQ hQ' hQG,
    Lp.coeFn_smul (2 * (l : ℝ) + d + 1) (degreeStep d l c G)] with ξ h1 h2 h3
  rw [h1, h3, ← h2, EuclideanSpace.inner_single_right]
  simp

/-- The degree-`(l + 1)` part of the pairing of `f` with a rotation of `g`, in terms of the
degree-`(l + 1)` parts of `f` and `g`. -/
theorem inner_harmonicProj_angularDeriv (l : ℕ) (i b : Fin (d + 1)) {f g : (𝔼 d) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ⟪harmonicProj d (l + 1) (fun ξ => f ξ), harmonicProj d (l + 1) (fun ξ => angularDeriv i b g ξ)⟫
      = (2 * (l : ℝ) + d + 1)
        * (⟪degreeStep d l i (harmonicProj d (l + 1) fun ξ => f ξ),
              degreeStep d l b (harmonicProj d (l + 1) fun ξ => g ξ)⟫
          - ⟪degreeStep d l b (harmonicProj d (l + 1) fun ξ => f ξ),
              degreeStep d l i (harmonicProj d (l + 1) fun ξ => g ξ)⟫) := by
  have hFm := harmonicProj_mem d (l + 1) fun ξ => f ξ
  obtain ⟨P, hP, hP', hPF⟩ := exists_harmonicPoly_of_mem hFm
  obtain ⟨Q, hQ, hQ', hQG⟩ := exists_harmonicPoly_of_mem (harmonicProj_mem d (l + 1) fun ξ => g ξ)
  obtain ⟨-, -, hQR⟩ := angularDeriv_harmonicPoly i b hQ hQ'
  have hc : ∀ P : MvPolynomial (Fin (d + 1)) ℝ, Continuous fun ξ : sphere (0 : 𝔼 d) 1 =>
      MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P := fun P =>
    (MvPolynomial.continuous_eval P).comp (by fun_prop)
  have hi : ∀ a c : Fin (d + 1), Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) P * ((ξ : 𝔼 d) a
        * MvPolynomial.eval (fun i => (ξ : 𝔼 d) i) (MvPolynomial.pderiv c Q)))
      (sphereMeasure (𝔼 d)) := fun a c =>
    integrable_sphere_of_continuous d _ ((hc P).mul (Continuous.mul (by fun_prop) (hc _)))
  rw [inner_harmonicProj_angularDeriv_poly i b hg hFm hP hP' hPF hQG, mul_sub,
    inner_degreeStep_eq_integral i b hQ hQ' hPF hQG,
    inner_degreeStep_eq_integral b i hQ hQ' hPF hQG, ← integral_sub (hi i b) (hi b i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [hQR ξ ξ.2, map_sub, map_mul, MvPolynomial.eval_X]
  ring

/-- Degree `0`: rotations of a function have mean `0`. -/
theorem harmonicProj_zero_angularDeriv (i b : Fin (d + 1)) {g : (𝔼 d) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    harmonicProj d 0 (fun ξ => angularDeriv i b g ξ) = 0 := by
  have hm := harmonicProj_mem d 0 fun ξ => angularDeriv i b g ξ
  obtain ⟨P, hP, hP', hPF⟩ := exists_harmonicPoly_of_mem hm
  obtain ⟨Q, hQ, hQ', hQG⟩ := exists_harmonicPoly_of_mem (harmonicProj_mem d 0 fun ξ => g ξ)
  have h := inner_harmonicProj_angularDeriv_poly i b hg hm hP hP' hPF hQG
  obtain ⟨-, -, hQR⟩ := angularDeriv_harmonicPoly i b hQ hQ'
  have h0 : ∀ c, MvPolynomial.pderiv c Q = 0 := fun c => by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      (Nat.le_zero.mp hQ.totalDegree_le), MvPolynomial.pderiv_C]
  rw [← inner_self_eq_zero (𝕜 := ℝ), h]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp [hQR ξ ξ.2, h0]

/-- `Π_j g = Π_j Φ` if `g` represents the class `Φ`. -/
theorem harmonicProj_of_ae_eq {j : ℕ} {g : sphere (0 : 𝔼 d) 1 → ℝ} {Φ : 𝓛 d}
    (h : g =ᵐ[sphereMeasure (𝔼 d)] Φ) :
    harmonicProj d j g = (sphericalHarmonic d j).starProjection Φ := by
  have hg : MemLp g 2 (sphereMeasure (𝔼 d)) := (Lp.memLp Φ).ae_eq h.symm
  have h1 : hg.toLp g = Φ := Lp.ext (hg.coeFn_toLp.trans h)
  unfold harmonicProj
  rw [dite_eq_left hg, h1]

/-- The inner product of two projections, in the subspace and in the whole space. -/
theorem inner_orthogonalProjectionOnto_eq {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    (K : Submodule ℝ 𝓗) [K.HasOrthogonalProjection] (x y : 𝓗) :
    ⟪K.orthogonalProjectionOnto x, K.orthogonalProjectionOnto y⟫
      = ⟪K.starProjection x, K.starProjection y⟫ := rfl

/-- Parseval for two classes in `L²(S^d)`, by degrees. -/
theorem hasSum_inner_starProjection (Φ Ψ : 𝓛 d) :
    HasSum (fun j => ⟪(sphericalHarmonic d j).starProjection Φ,
      (sphericalHarmonic d j).starProjection Ψ⟫) ⟪Φ, Ψ⟫ := by
  have h := hasSum_inner_orthogonalProjectionOnto (𝕜 := ℝ) (sphericalHarmonic d)
    (sphericalHarmonic_orthogonalFamily d) (sphericalHarmonic_iSup_dense d) Φ Ψ
  simp only [inner_orthogonalProjectionOnto_eq] at h
  exact h

/-- Parseval for the pairing of a smooth function with a rotation of a smooth function. -/
theorem hasSum_inner_harmonicProj_angularDeriv (i b : Fin (d + 1)) {f g : (𝔼 d) → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j => ⟪harmonicProj d j (fun ξ => f ξ),
        harmonicProj d j (fun ξ => angularDeriv i b g ξ)⟫)
      (∫ ξ, f ξ * angularDeriv i b g ξ ∂(sphereMeasure (𝔼 d))) := by
  have hf2 := memLp_sphere_of_continuousOn_homExt d f hf.continuousOn
  have hg2 := memLp_angularDeriv i b hg
  have h := hasSum_inner_starProjection (hf2.toLp _) (hg2.toLp _)
  rw [inner_eq_integral_of_aeeq _ _ hf2.coeFn_toLp hg2.coeFn_toLp] at h
  simp only [← harmonicProj_of_ae_eq hf2.coeFn_toLp.symm,
    ← harmonicProj_of_ae_eq hg2.coeFn_toLp.symm] at h
  exact h

/-! ### The vector ladder -/

/-- The ladder identity, polarized in the function and in the coordinate. -/
theorem ladder_polar (l : ℕ) (a b : Fin (d + 1)) {φ ψ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) (hψ : ψ ∈ sphericalHarmonic d (l + 1)) :
    (2 * (l : ℝ) + d + 3) * (⟪degreeStep d (l + 2) a φ, degreeStep d (l + 2) b ψ⟫
        + ⟪degreeStep d (l + 2) b φ, degreeStep d (l + 2) a ψ⟫)
      = 2 * (if a = b then ⟪φ, ψ⟫ else 0)
        + (2 * (l : ℝ) + d - 1) * (⟪degreeStep d l a φ, degreeStep d l b ψ⟫
          + ⟪degreeStep d l b φ, degreeStep d l a ψ⟫) := by
  have h : (2 * (l : ℝ) + d + 3) * (⟪degreeStep d (l + 2) a φ, degreeStep d (l + 2) b ψ⟫
        + ⟪degreeStep d (l + 2) b φ, degreeStep d (l + 2) a ψ⟫)
      = 2 * (⟪(EuclideanSpace.single a 1 : 𝔼 d), EuclideanSpace.single b 1⟫ * ⟪φ, ψ⟫)
        + (2 * (l : ℝ) + d - 1) * (⟪degreeStep d l a φ, degreeStep d l b ψ⟫
          + ⟪degreeStep d l b φ, degreeStep d l a ψ⟫) :=
    ladder_split_polar (d := d) (H := sphericalHarmonic d) (m := sphereMul d)
      sphereMul_add sphereMul_smul (fun a ha => sphere_harmonicLadder ha) l
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) hφ hψ
  have e : ⟪(EuclideanSpace.single a 1 : 𝔼 d), EuclideanSpace.single b 1⟫ * ⟪φ, ψ⟫
      = if a = b then ⟪φ, ψ⟫ else 0 :=
    (congrArg (fun t => t * ⟪φ, ψ⟫) (inner_single_single a b)).trans (by split_ifs <;> simp)
  linear_combination h + 2 * e

/-- Coordinates commute, and `ξ_a φ` has only the degrees `l` and `l + 2`:
`⟨Π_{l+2} ξ_a φ, Π_{l+2} ξ_b ψ⟩ + ⟨Π_l ξ_a φ, Π_l ξ_b ψ⟩` is symmetric in `a, b`. -/
theorem inner_degreeStep_add_comm (l : ℕ) (a b : Fin (d + 1)) {φ ψ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) (hψ : ψ ∈ sphericalHarmonic d (l + 1)) :
    ⟪degreeStep d (l + 2) a φ, degreeStep d (l + 2) b ψ⟫
        + ⟪degreeStep d l a φ, degreeStep d l b ψ⟫
      = ⟪degreeStep d (l + 2) b φ, degreeStep d (l + 2) a ψ⟫
        + ⟪degreeStep d l b φ, degreeStep d l a ψ⟫ := by
  have h : ⟪sphereMul d (EuclideanSpace.single a 1) φ, sphereMul d (EuclideanSpace.single b 1) ψ⟫
      = ⟪sphereMul d (EuclideanSpace.single b 1) φ, sphereMul d (EuclideanSpace.single a 1) ψ⟫ :=
    (sphereMul_symm d _ φ _).trans ((congrArg (fun z => ⟪φ, z⟫) (sphereMul_comm _ _ ψ)).trans
      (sphereMul_symm d _ φ _).symm)
  exact (inner_sphereMul_split l a b hφ hψ).symm.trans
    (h.trans (inner_sphereMul_split l b a hφ hψ))

/-- `∑_b |ξ_b φ|² = |φ|²`, split into degrees. -/
theorem sum_normSq_degreeStep_add (l : ℕ) {φ : 𝓛 d} (hφ : φ ∈ sphericalHarmonic d (l + 1)) :
    ∑ b, ‖degreeStep d (l + 2) b φ‖ ^ 2 + ∑ b, ‖degreeStep d l b φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have h : ∀ b, ‖degreeStep d (l + 2) b φ‖ ^ 2 + ‖degreeStep d l b φ‖ ^ 2
      = ⟪φ, sphereMul d (EuclideanSpace.single b 1) (sphereMul d (EuclideanSpace.single b 1) φ)⟫ :=
    fun b => by
      rw [← sphereMul_symm, inner_sphereMul_split l b b hφ hφ, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun b _ => h b, ← inner_sum,
    sum_sphereMul_sphereMul, real_inner_self_eq_norm_sq]

/-- `∑_b ‖Π_l(ξ_b φ)‖² = (l + 1) / (2 l + d + 1) ‖φ‖²` and
`∑_b ‖Π_{l+2}(ξ_b φ)‖² = (l + d) / (2 l + d + 1) ‖φ‖²` for `φ` of degree `l + 1`. -/
theorem sum_normSq_degreeStep (l : ℕ) {φ : 𝓛 d} (hφ : φ ∈ sphericalHarmonic d (l + 1)) :
    (2 * (l : ℝ) + d + 1) * ∑ b, ‖degreeStep d l b φ‖ ^ 2 = (l + 1) * ‖φ‖ ^ 2 ∧
      (2 * (l : ℝ) + d + 1) * ∑ b, ‖degreeStep d (l + 2) b φ‖ ^ 2 = (l + d) * ‖φ‖ ^ 2 := by
  have h1 := sum_normSq_degreeStep_add l hφ
  have h : ∀ b, (2 * (l : ℝ) + d + 3) * ‖degreeStep d (l + 2) b φ‖ ^ 2
      = ‖φ‖ ^ 2 + (2 * (l : ℝ) + d - 1) * ‖degreeStep d l b φ‖ ^ 2 := fun b => by
    have h := ladder_polar l b b hφ hφ
    simp only [real_inner_self_eq_norm_sq, ite_true] at h
    linarith
  have h2 : (2 * (l : ℝ) + d + 3) * ∑ b, ‖degreeStep d (l + 2) b φ‖ ^ 2
      = (d + 1) * ‖φ‖ ^ 2 + (2 * (l : ℝ) + d - 1) * ∑ b, ‖degreeStep d l b φ‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun b _ => h b, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    simp
  generalize ∑ b, ‖degreeStep d (l + 2) b φ‖ ^ 2 = X at h1 h2 ⊢
  generalize ∑ b, ‖degreeStep d l b φ‖ ^ 2 = Y at h1 h2 ⊢
  generalize ‖φ‖ ^ 2 = N at h1 h2 ⊢
  constructor
  · linear_combination (1 / 2 : ℝ) * (2 * (l : ℝ) + d + 3) * h1 - (1 / 2 : ℝ) * h2
  · linear_combination (1 / 2 : ℝ) * (2 * (l : ℝ) + d - 1) * h1 + (1 / 2 : ℝ) * h2

/-- The antisymmetric pairing of two lower parts, in terms of the symmetric ones. -/
theorem inner_degreeStep_sub (l : ℕ) (a b : Fin (d + 1)) {φ ψ : 𝓛 d}
    (hφ : φ ∈ sphericalHarmonic d (l + 1)) (hψ : ψ ∈ sphericalHarmonic d (l + 1)) :
    (2 * (l : ℝ) + d + 1) * (⟪degreeStep d l a φ, degreeStep d l b ψ⟫
        - ⟪degreeStep d l b φ, degreeStep d l a ψ⟫)
      = (if a = b then ⟪φ, ψ⟫ else 0)
        + (2 * (l : ℝ) + d - 1) * ⟪degreeStep d l a φ, degreeStep d l b ψ⟫
        - (2 * (l : ℝ) + d + 3) * ⟪degreeStep d (l + 2) a φ, degreeStep d (l + 2) b ψ⟫ := by
  have h1 := ladder_polar l a b hφ hψ
  have h2 := inner_degreeStep_add_comm l a b hφ hψ
  linear_combination (1 / 2 : ℝ) * h1 + (2 * (l : ℝ) + d + 3) / 2 * h2

/-- **The form of `𝒯` on degree `l + 1`.** With `w = ∑_i ξ_i φ_i`,
`(2l + d + 1) ∑_{i,b} (⟨Π_l ξ_i φ_i, Π_l ξ_b φ_b⟩ - ⟨Π_l ξ_b φ_i, Π_l ξ_i φ_b⟩)
= ∑ ‖φ_i‖² + (2l + d - 1) ‖Π_l w‖² - (2l + d + 3) ‖Π_{l+2} w‖²`. -/
theorem vector_ladder (l : ℕ) {φ : Fin (d + 1) → 𝓛 d}
    (hφ : ∀ i, φ i ∈ sphericalHarmonic d (l + 1)) :
    ∑ i, ∑ b, (2 * (l : ℝ) + d + 1) * (⟪degreeStep d l i (φ i), degreeStep d l b (φ b)⟫
        - ⟪degreeStep d l b (φ i), degreeStep d l i (φ b)⟫)
      = ∑ i, ‖φ i‖ ^ 2 + (2 * (l : ℝ) + d - 1) * ‖∑ i, degreeStep d l i (φ i)‖ ^ 2
        - (2 * (l : ℝ) + d + 3) * ‖∑ i, degreeStep d (l + 2) i (φ i)‖ ^ 2 := by
  have hn : ∀ j, ‖∑ i, degreeStep d j i (φ i)‖ ^ 2
      = ∑ i, ∑ b, ⟪degreeStep d j i (φ i), degreeStep d j b (φ b)⟫ := fun j => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  simp only [inner_degreeStep_sub l _ _ (hφ _) (hφ _), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    real_inner_self_eq_norm_sq, ← Finset.mul_sum, hn]

/-- The bounds `-(l + 1)` and `l + d` for the form of `𝒯` on degree `l + 1`. -/
theorem vector_ladder_bounds (l : ℕ) {φ : Fin (d + 1) → 𝓛 d}
    (hφ : ∀ i, φ i ∈ sphericalHarmonic d (l + 1)) :
    -((l : ℝ) + 1) * ∑ i, ‖φ i‖ ^ 2
        ≤ ∑ i, ∑ b, (2 * (l : ℝ) + d + 1) * (⟪degreeStep d l i (φ i), degreeStep d l b (φ b)⟫
          - ⟪degreeStep d l b (φ i), degreeStep d l i (φ b)⟫) ∧
      ∑ i, ∑ b, (2 * (l : ℝ) + d + 1) * (⟪degreeStep d l i (φ i), degreeStep d l b (φ b)⟫
          - ⟪degreeStep d l b (φ i), degreeStep d l i (φ b)⟫)
        ≤ ((l : ℝ) + d) * ∑ i, ‖φ i‖ ^ 2 := by
  -- Cauchy–Schwarz for the array `(i, b) ↦ Π_j(ξ_b φ_i)` and its transpose
  have hcs : ∀ j, ∑ i, ∑ b, ⟪degreeStep d j b (φ i), degreeStep d j i (φ b)⟫
      ≤ ∑ i, ∑ b, ‖degreeStep d j b (φ i)‖ ^ 2 := fun j => by
    have h : ∀ i b, ⟪degreeStep d j b (φ i), degreeStep d j i (φ b)⟫
        ≤ 1 / 2 * (‖degreeStep d j b (φ i)‖ ^ 2 + ‖degreeStep d j i (φ b)‖ ^ 2) := fun i b => by
      have := real_inner_le_norm (degreeStep d j b (φ i)) (degreeStep d j i (φ b))
      nlinarith [sq_nonneg (‖degreeStep d j b (φ i)‖ - ‖degreeStep d j i (φ b)‖)]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => h i b).trans (le_of_eq ?_)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i b => ‖degreeStep d j i (φ b)‖ ^ 2)]
    ring
  have hn : ∀ j, 0 ≤ ∑ i, ∑ b, ⟪degreeStep d j i (φ i), degreeStep d j b (φ b)⟫ := fun j => by
    have : ∑ i, ∑ b, ⟪degreeStep d j i (φ i), degreeStep d j b (φ b)⟫
        = ‖∑ i, degreeStep d j i (φ i)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum]
    rw [this]; positivity
  have hlow : (2 * (l : ℝ) + d + 1) * ∑ i, ∑ b, ‖degreeStep d l b (φ i)‖ ^ 2
      = (l + 1) * ∑ i, ‖φ i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (sum_normSq_degreeStep l (hφ i)).1
  have hup : (2 * (l : ℝ) + d + 1) * ∑ i, ∑ b, ‖degreeStep d (l + 2) b (φ i)‖ ^ 2
      = (l + d) * ∑ i, ‖φ i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (sum_normSq_degreeStep l (hφ i)).2
  have hcomm : ∑ i, ∑ b, ⟪degreeStep d (l + 2) i (φ i), degreeStep d (l + 2) b (φ b)⟫
        + ∑ i, ∑ b, ⟪degreeStep d l i (φ i), degreeStep d l b (φ b)⟫
      = ∑ i, ∑ b, ⟪degreeStep d (l + 2) b (φ i), degreeStep d (l + 2) i (φ b)⟫
        + ∑ i, ∑ b, ⟪degreeStep d l b (φ i), degreeStep d l i (φ b)⟫ := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
      inner_degreeStep_add_comm l i b (hφ i) (hφ b)
  have hc : (0 : ℝ) ≤ 2 * (l : ℝ) + d + 1 := by positivity
  have a1 := mul_le_mul_of_nonneg_left (hcs l) hc
  have a2 := mul_le_mul_of_nonneg_left (hcs (l + 2)) hc
  have a3 := mul_nonneg hc (hn l)
  have a4 := mul_nonneg hc (hn (l + 2))
  have a5 := congrArg (fun t => (2 * (l : ℝ) + d + 1) * t) hcomm
  simp only [mul_add] at a5
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  constructor <;> linarith

/-! ### The degree decomposition of `∫ U · 𝒯 U` -/

/-- `harmonicComponentSq` is the squared norm of `harmonicProj`. -/
theorem harmonicComponentSq_eq_normSq (d j : ℕ) (g : (𝔼 d) → ℝ) :
    harmonicComponentSq d j g = ‖harmonicProj d j fun ξ => g ξ‖ ^ 2 := by
  classical
  unfold harmonicComponentSq harmonicProj
  split_ifs with h
  · rfl
  · simp

/-- `Π_m(ξ · U_j) = ∑_i Π_m(ξ_i Π_j U_i)`. -/
theorem harmonicProj_inner_degreePart (j m : ℕ) (U : (𝔼 d) → 𝔼 d) :
    harmonicProj d m (fun ξ => ⟪(ξ : 𝔼 d), degreePart d j U ξ⟫)
      = ∑ i, degreeStep d m i (harmonicProj d j fun ξ => U ξ i) := by
  have h : (fun ξ : sphere (0 : 𝔼 d) 1 => (⟪(ξ : 𝔼 d), degreePart d j U ξ⟫ : ℝ))
      =ᵐ[sphereMeasure (𝔼 d)] (∑ i, sphereMul d (EuclideanSpace.single i 1)
        (harmonicProj d j fun ξ => U ξ i) : 𝓛 d) := by
    have h1 := Lp.coeFn_finsetSum Finset.univ fun i => sphereMul d (EuclideanSpace.single i 1)
        (harmonicProj d j fun ξ => U ξ i)
    have h2 : ∀ᵐ ξ ∂(sphereMeasure (𝔼 d)), ∀ i, sphereMul d (EuclideanSpace.single i 1)
        (harmonicProj d j fun ξ => U ξ i) ξ
          = (ξ : 𝔼 d) i * harmonicProj d j (fun ξ => U ξ i) ξ :=
      ae_all_iff.mpr fun i => by
        filter_upwards [coeFn_sphereMul d (EuclideanSpace.single i 1)
          (harmonicProj d j fun ξ => U ξ i)] with ξ h3
        rw [h3, EuclideanSpace.inner_single_right]; simp
    filter_upwards [h1, h2] with ξ h3 h4
    rw [h3, Finset.sum_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h4 i]
    simp only [degreePart, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  rw [harmonicProj_of_ae_eq h, map_sum]
  rfl

/-- The degree-`(l + 1)` contribution as a form in the multiplication operators. -/
theorem degreeCurrent_succ (l : ℕ) (U : (𝔼 d) → 𝔼 d) :
    degreeCurrent d (l + 1) U
      = ∑ i, ∑ b, (2 * (l : ℝ) + d + 1)
        * (⟪degreeStep d l i (harmonicProj d (l + 1) fun ξ => U ξ i),
              degreeStep d l b (harmonicProj d (l + 1) fun ξ => U ξ b)⟫
          - ⟪degreeStep d l b (harmonicProj d (l + 1) fun ξ => U ξ i),
              degreeStep d l i (harmonicProj d (l + 1) fun ξ => U ξ b)⟫) := by
  rw [vector_ladder l (φ := fun i => harmonicProj d (l + 1) fun ξ => U ξ i)
    (fun i => harmonicProj_mem d _ _)]
  simp only [degreeCurrent, harmonicComponentSq_eq_normSq, harmonicProj_inner_degreePart,
    Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  push_cast
  ring_nf

/-- Constants do not contribute. -/
theorem degreeCurrent_zero (U : (𝔼 d) → 𝔼 d) : degreeCurrent d 0 U = 0 := by
  -- `Π_0 U` is a constant vector `c`
  have hc : ∀ i : Fin (d + 1), ∃ c : ℝ, harmonicProj d 0 (fun ξ => U ξ i)
      =ᵐ[sphereMeasure (𝔼 d)] fun _ => c := fun i => by
    obtain ⟨P, hP, -, hPF⟩ := exists_harmonicPoly_of_mem (harmonicProj_mem d 0 fun ξ => U ξ i)
    obtain ⟨c, hc⟩ := evalPoly_homogeneous_zero_const d P hP
    exact ⟨c, hPF.trans (Filter.Eventually.of_forall fun ξ => hc ξ)⟩
  choose c hc using hc
  have h1 : ∑ i, harmonicComponentSq d 0 (fun ξ => U ξ i) = ∑ i, c i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [harmonicComponentSq_eq_normSq, ← real_inner_self_eq_norm_sq,
      inner_eq_integral_of_aeeq _ _ (hc i) (hc i)]
    simp [pow_two]
  -- `ξ · c` has degree `1` and norm `|c|² / (d + 1)`
  set w : 𝔼 d := WithLp.toLp 2 c with hw
  have h2 : (fun ξ : sphere (0 : 𝔼 d) 1 => (⟪(ξ : 𝔼 d), degreePart d 0 U ξ⟫ : ℝ))
      =ᵐ[sphereMeasure (𝔼 d)] fun ξ => ⟪(ξ : 𝔼 d), w⟫ := by
    filter_upwards [ae_all_iff.mpr hc] with ξ h3
    simp only [degreePart, PiLp.inner_apply, h3, hw]
  have hmem : ∃ φ ∈ sphericalHarmonic d 1, φ =ᵐ[sphereMeasure (𝔼 d)]
      fun ξ => (⟪(ξ : 𝔼 d), w⟫ : ℝ) := by
    have hm : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => (⟪(ξ : 𝔼 d), w⟫ : ℝ)) 2
        (sphereMeasure (𝔼 d)) := (memLp_top_inner_sphere d w).mono_exponent le_top
    refine ⟨hm.toLp _, ?_, hm.coeFn_toLp⟩
    rw [sphericalHarmonic_one_eq]
    exact Submodule.subset_span ⟨w, hm.coeFn_toLp⟩
  obtain ⟨φ, hφm, hφ⟩ := hmem
  have h3 : harmonicProj d 1 (fun ξ => ⟪(ξ : 𝔼 d), degreePart d 0 U ξ⟫) = φ := by
    rw [harmonicProj_of_ae_eq (h2.trans hφ.symm)]
    exact Submodule.starProjection_eq_self_iff.mpr hφm
  have h4 : ‖φ‖ ^ 2 = (∑ i, c i ^ 2) / (d + 1) := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hφ hφ, sphere_inner_moment,
      real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [degreeCurrent, h1, zero_add, h3, h4]
  simp only [ite_true, Nat.cast_zero, mul_zero, zero_add, add_zero]
  field_simp
  ring

/-- The first harmonic of `U_i` is `⟨ξ, a⟩` with `a_b = (B e_b)_i`, `B = firstHarmonic U`. -/
theorem coeff_harmonicProj_one {U : (𝔼 d) → 𝔼 d} (hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ)
    (i b : Fin (d + 1)) {a : 𝔼 d} (ha : harmonicProj d 1 (fun ξ => U ξ i)
      =ᵐ[sphereMeasure (𝔼 d)] fun ξ => ⟪(ξ : 𝔼 d), a⟫) :
    a b = firstHarmonic U (EuclideanSpace.single b 1) i := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨β, hβm, hβ⟩ := exists_mem_of_harmonicPoly (d := d) (j := 1)
    (P := MvPolynomial.X b) (MvPolynomial.isHomogeneous_X ℝ b) (by
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hcb : c = b
      · subst hcb; simp
      · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hcb)])
  have hU2 : MemLp (fun ξ : sphere (0 : 𝔼 d) 1 => U ξ i) 2 (sphereMeasure (𝔼 d)) :=
    memLp_sphere_of_continuousOn_homExt d (fun ξ => U ξ i)
      (contDiffOn_homExt_CLM_comp (EuclideanSpace.proj i : (𝔼 d) →L[ℝ] ℝ) hU).continuousOn
  have e1 := inner_harmonicProj_eq_integral hβm hβ hU2
  have e2 := inner_eq_integral_of_aeeq β _ hβ ha
  have e3 := sphere_inner_moment d (EuclideanSpace.single b 1) a
  have e4 := sphere_integral_inner_mul_inner hU (EuclideanSpace.single b 1)
    (EuclideanSpace.single i 1)
  simp only [MvPolynomial.eval_X] at e1 e2
  simp only [EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul, map_one] at e3 e4
  have e5 := (e3.symm.trans (e2.symm.trans e1)).trans e4
  field_simp at e5
  exact e5

/-- The lower part of `ξ_b Π_1 U_i` is the constant `(B e_b)_i / (d + 1)`. -/
theorem degreeStep_zero_ae_eq {U : (𝔼 d) → 𝔼 d} (hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ)
    (i b : Fin (d + 1)) :
    degreeStep d 0 b (harmonicProj d 1 fun ξ => U ξ i)
      =ᵐ[sphereMeasure (𝔼 d)] fun _ => firstHarmonic U (EuclideanSpace.single b 1) i / (d + 1) := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨P, hP, hP', hPF⟩ := exists_harmonicPoly_of_mem (harmonicProj_mem d 1 fun ξ => U ξ i)
  obtain ⟨a, ha⟩ := evalPoly_homogeneous_one_linear d P hP
  have h7 := coeff_harmonicProj_one hU i b
    (hPF.trans (Filter.Eventually.of_forall fun ξ => ha ξ))
  filter_upwards [degreeStep_ae_eq_pderiv (l := 0) b hP hP' hPF] with ξ h8
  rw [eval_pderiv_of_linear ha b ξ, h7] at h8
  rw [eq_div_iff hd, ← h8]
  push_cast
  ring

/-- The first harmonic contributes `((tr B)² - tr B²) / (d + 1)`, `B = firstHarmonic U`. -/
theorem degreeCurrent_one {U : (𝔼 d) → 𝔼 d} (hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) :
    degreeCurrent d 1 U
      = ((∑ i, firstHarmonic U (EuclideanSpace.single i 1) i) ^ 2
          - ∑ i, ∑ b, firstHarmonic U (EuclideanSpace.single i 1) b
            * firstHarmonic U (EuclideanSpace.single b 1) i) / (d + 1) := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  have hin : ∀ i b i' b' : Fin (d + 1),
      ⟪degreeStep d 0 b (harmonicProj d 1 fun ξ => U ξ i),
        degreeStep d 0 b' (harmonicProj d 1 fun ξ => U ξ i')⟫
      = firstHarmonic U (EuclideanSpace.single b 1) i / (d + 1)
        * (firstHarmonic U (EuclideanSpace.single b' 1) i' / (d + 1)) := fun i b i' b' =>
    (inner_eq_integral_of_aeeq _ _ (degreeStep_zero_ae_eq hU i b)
      (degreeStep_zero_ae_eq hU i' b')).trans (by simp)
  have h := degreeCurrent_succ 0 U
  simp only [zero_add, hin] at h
  rw [h, pow_two, Finset.sum_mul_sum, sub_div, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  push_cast
  field_simp
  ring

/-- The eigenvalue bounds of (E.A4): `-j ≤ 𝒯 ≤ j + d - 1` on degree `j ≥ 1`. -/
theorem degreeCurrent_bounds {j : ℕ} (hj : 1 ≤ j) (U : (𝔼 d) → 𝔼 d) :
    -(j : ℝ) * (∑ i, harmonicComponentSq d j fun ξ => U ξ i) ≤ degreeCurrent d j U ∧
      degreeCurrent d j U ≤ ((j : ℝ) + d - 1) * ∑ i, harmonicComponentSq d j fun ξ => U ξ i := by
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
  have h := vector_ladder_bounds l (φ := fun i => harmonicProj d (l + 1) fun ξ => U ξ i)
    (fun i => harmonicProj_mem d _ _)
  simp only [degreeCurrent_succ, harmonicComponentSq_eq_normSq]
  push_cast
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  ring

/-- **(E.A4).** `∫ U · 𝒯 U` is the sum of the contributions of the degrees. -/
theorem hasSum_degreeCurrent {U : (𝔼 d) → 𝔼 d} (hU : ContDiffOn ℝ ∞ (homExt U) {0}ᶜ) :
    HasSum (fun j => degreeCurrent d j U)
      (∫ ξ, ⟪U ξ, currentOperator U ξ⟫ ∂(sphereMeasure (𝔼 d))) := by
  have hc : ∀ i, ContDiffOn ℝ ∞ (homExt fun ξ => U ξ i) {0}ᶜ := fun i =>
    contDiffOn_homExt_CLM_comp (EuclideanSpace.proj i : (𝔼 d) →L[ℝ] ℝ) hU
  have h := hasSum_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
    hasSum_sum (s := Finset.univ) fun b (_ : b ∈ Finset.univ) =>
      hasSum_inner_harmonicProj_angularDeriv i b (hc i) (hc b)
  have hv : ∫ ξ, ⟪U ξ, currentOperator U ξ⟫ ∂(sphereMeasure (𝔼 d))
      = ∑ i, ∑ b, ∫ ξ, U ξ i * angularDeriv i b (fun ζ => U ζ b) ξ ∂(sphereMeasure (𝔼 d)) := by
    have hp : ∀ ξ : 𝔼 d, ⟪U ξ, currentOperator U ξ⟫
        = ∑ i, ∑ b, U ξ i * angularDeriv i b (fun ζ => U ζ b) ξ := fun ξ => by
      simp only [currentOperator, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
    simp only [hp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun b _ =>
      integrable_mul_angularDeriv i b (hc i) (hc b)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun b _ =>
      integrable_mul_angularDeriv i b (hc i) (hc b)
  rw [hv]
  have ht : (fun j => degreeCurrent d j U) = fun j => ∑ i, ∑ b,
      ⟪harmonicProj d j (fun ξ => U ξ i),
        harmonicProj d j (fun ξ => angularDeriv i b (fun ζ => U ζ b) ξ)⟫ := by
    funext j
    rcases j with _ | l
    · simp only [degreeCurrent_zero, harmonicProj_zero_angularDeriv _ _ (hc _), inner_zero_right,
        Finset.sum_const_zero]
    · rw [degreeCurrent_succ]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
        (inner_harmonicProj_angularDeriv l i b (f := fun ζ => U ζ i) (hc b)).symm
  rw [ht]
  exact h

end HarmonicMap
