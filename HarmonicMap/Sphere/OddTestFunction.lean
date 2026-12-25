module

public import HarmonicMap.Sphere.GradPairing

/-!
# A test function with given components of odd degree

`main.tex` lines 3168–3178. For finitely many `ψ_i` of degree `2 i + 1` there is a smooth function
`y` with `∫ |∇y|² = ∑ λ_{2i+1} ‖ψ_i‖²` and with the pairings of the preceding file summed over `i`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The degree-0 extension of a linear coordinate is smooth off the origin. -/
theorem contDiffOn_homExt_inner_left (a : 𝔼 6) :
    ContDiffOn ℝ ∞ (homExt fun x => (⟪x, a⟫ : ℝ)) {0}ᶜ := by
  have he : (fun x : 𝔼 6 => (⟪x, a⟫ : ℝ)) = fun x => (innerSL ℝ a) x := by
    funext x; rw [innerSL_apply_apply]; exact real_inner_comm a x
  rw [he]; exact contDiffOn_homExt_of_contDiffOn (innerSL ℝ a).contDiff.contDiffOn

/-- Linearity of the Dirichlet pairing in the right field over a finite sum. -/
private theorem gradInner_homExt_finsum_right {f : (𝔼 6) → ℝ} {N : ℕ} {g : ℕ → (𝔼 6) → ℝ}
    (hg : ∀ i ∈ Finset.range N, ContDiffOn ℝ ∞ (homExt (g i)) {0}ᶜ)
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    gradInner (homExt f) (homExt fun x => ∑ i ∈ Finset.range N, g i x) ξ
      = ∑ i ∈ Finset.range N, gradInner (homExt f) (homExt (g i)) ξ := by
  have hne : ξ ≠ 0 := by rintro rfl; simp at hξ
  have hmem : ({0}ᶜ : Set (𝔼 6)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hne
  have hgd : ∀ i ∈ Finset.range N, DifferentiableAt ℝ (homExt (g i)) ξ := fun i hi =>
    ((hg i hi).contDiffAt hmem).differentiableAt (by norm_num)
  have hsum : (homExt fun x => ∑ i ∈ Finset.range N, g i x)
      = fun x => ∑ i ∈ Finset.range N, homExt (g i) x := rfl
  simp only [gradInner, hsum, fderiv_fun_sum hgd]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_apply, inner_sum]

/-- The polynomial test field, as an `L²` combination, pairs with each linear coordinate through
the key Green identity, summed over the degrees. -/
theorem test_pairing {N : ℕ} {P : ℕ → MvPolynomial (Fin 7) ℝ}
    (hP : ∀ i, (P i).IsHomogeneous (2 * i + 1))
    (hP' : ∀ i, (∑ k, (MvPolynomial.pderiv k) ((MvPolynomial.pderiv k) (P i))) = 0)
    {ψ : ℕ → 𝓛 6} (hψ : ∀ i, ψ i ∈ sphericalHarmonic 6 (2 * i + 1))
    (hψP : ∀ i, ψ i =ᵐ[sphereMeasure (𝔼 6)]
      fun ξ => MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) (P i))
    {w : (𝔼 6) → ℝ} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) (a : 𝔼 6) :
    (∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
        (homExt fun x => ∑ i ∈ Finset.range N, MvPolynomial.eval (fun j => x j) (P i)) ξ
        ∂(sphereMeasure (𝔼 6)))
      = ∑ i ∈ Finset.range N,
          ((2 * (i : ℝ) + 6)
              * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i) fun ξ => w ξ), ψ i⟫
            - (2 * (i : ℝ) + 1)
              * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i + 2) fun ξ => w ξ), ψ i⟫) := by
  have hva := contDiffOn_homExt_inner_left a
  have hint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
        (homExt fun x => MvPolynomial.eval (fun j => x j) (P i)) ξ) (sphereMeasure (𝔼 6)) :=
    fun i => integrable_sphere_of_continuous 6 _
      ((continuous_sphere_restrict hw.continuousOn).mul
        ((continuousOn_gradInner hva (contDiffOn_homExt_evalPoly 6 (P i))
            isOpen_compl_singleton).comp_continuous continuous_subtype_val
          fun ξ => ne_zero_of_mem_unit_sphere ξ))
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
          (homExt fun x => ∑ i ∈ Finset.range N, MvPolynomial.eval (fun j => x j) (P i)) ξ
        = ∑ i ∈ Finset.range N, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ))
            (homExt fun x => MvPolynomial.eval (fun j => x j) (P i)) ξ := fun ξ => by
    rw [gradInner_homExt_finsum_right (fun i _ => contDiffOn_homExt_evalPoly 6 (P i)) ξ.2,
      Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_gradInner_inner hw a (hP i) (hP' i) (hψ i) (hψP i)]
  push_cast; ring

/-- The Dirichlet energy of the polynomial test field is the weighted sum of the component
masses. -/
theorem test_energy {N : ℕ} {P : ℕ → MvPolynomial (Fin 7) ℝ}
    (hP : ∀ i, (P i).IsHomogeneous (2 * i + 1))
    (hP' : ∀ i, (∑ k, (MvPolynomial.pderiv k) ((MvPolynomial.pderiv k) (P i))) = 0)
    {ψ : ℕ → 𝓛 6} (_hψ : ∀ i, ψ i ∈ sphericalHarmonic 6 (2 * i + 1))
    (hψP : ∀ i, ψ i =ᵐ[sphereMeasure (𝔼 6)]
      fun ξ => MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) (P i)) :
    (∫ ξ, gradNormSq (homExt fun x : 𝔼 6 => ∑ i ∈ Finset.range N,
          MvPolynomial.eval (fun j => x j) (P i)) ξ ∂(sphereMeasure (𝔼 6)))
      = ∑ i ∈ Finset.range N, sphericalEigenvalue 6 (2 * i + 1) * ‖ψ i‖ ^ 2 := by
  obtain ⟨ev, hevd⟩ : ∃ f : ℕ → (𝔼 6) → ℝ,
      (fun i x => MvPolynomial.eval (fun j => x j) (P i)) = f := ⟨_, rfl⟩
  have hevv : ∀ i x, ev i x = MvPolynomial.eval (fun j => x j) (P i) :=
    fun i x => (congrFun (congrFun hevd i) x).symm
  have hgoal : (fun x : 𝔼 6 => ∑ i ∈ Finset.range N, MvPolynomial.eval (fun j => x j) (P i))
      = fun x => ∑ i ∈ Finset.range N, ev i x := by
    funext x; exact Finset.sum_congr rfl fun i _ => (hevv i x).symm
  rw [hgoal]
  have hes : ∀ i, ContDiffOn ℝ ∞ (homExt (ev i)) {0}ᶜ := fun i =>
    (congrFun hevd i) ▸ contDiffOn_homExt_evalPoly 6 (P i)
  have hys : ContDiffOn ℝ ∞ (homExt fun x => ∑ i ∈ Finset.range N, ev i x) {0}ᶜ :=
    ContDiffOn.sum fun i _ => hes i
  have ceval : ∀ i, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ev i ξ := fun i =>
    continuous_sphere_restrict (hes i).continuousOn
  have iG : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradInner (homExt fun x => ∑ j ∈ Finset.range N, ev j x) (homExt (ev i)) ξ)
      (sphereMeasure (𝔼 6)) := fun i =>
    integrable_sphere_of_continuous 6 _
      ((continuousOn_gradInner hys (hes i) isOpen_compl_singleton).comp_continuous
        continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ)
  have hself : ∀ i ∈ Finset.range N,
      (∫ ξ, ev i ξ * (∑ j ∈ Finset.range N, ev j ξ) ∂(sphereMeasure (𝔼 6))) = ‖ψ i‖ ^ 2 :=
    fun i hi => by
    have hij : ∀ j, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ev i ξ * ev j ξ)
        (sphereMeasure (𝔼 6)) := fun j =>
      integrable_sphere_of_continuous 6 _ ((ceval i).mul (ceval j))
    have horth : ∀ j, j ≠ i → (∫ ξ, ev i ξ * ev j ξ ∂(sphereMeasure (𝔼 6))) = 0 := fun j hji =>
      (integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hevv])).trans
        (harmonicPoly_integral_orthogonal 6 (by omega : 2 * i + 1 ≠ 2 * j + 1)
          (P i) (P j) (hP i) (hP' i) (hP j) (hP' j))
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ => Finset.mul_sum _ _ _),
      integral_finsetSum _ fun j _ => hij j,
      Finset.sum_eq_single_of_mem i hi fun j _ hji => horth j hji,
      ← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq (ψ i) (ψ i) (hψP i) (hψP i)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [hevv])
  calc (∫ ξ, gradNormSq (homExt fun x => ∑ i ∈ Finset.range N, ev i x) ξ
          ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, gradInner (homExt fun x => ∑ j ∈ Finset.range N, ev j x)
          (homExt fun x => ∑ i ∈ Finset.range N, ev i x) ξ ∂(sphereMeasure (𝔼 6)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
          (gradInner_self _ (ξ : 𝔼 6)).symm)
    _ = ∫ ξ, ∑ i ∈ Finset.range N,
          gradInner (homExt fun x => ∑ j ∈ Finset.range N, ev j x) (homExt (ev i)) ξ
          ∂(sphereMeasure (𝔼 6)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
          gradInner_homExt_finsum_right (fun i _ => hes i) ξ.2)
    _ = ∑ i ∈ Finset.range N, ∫ ξ,
          gradInner (homExt fun x => ∑ j ∈ Finset.range N, ev j x) (homExt (ev i)) ξ
          ∂(sphereMeasure (𝔼 6)) :=
        integral_finsetSum _ fun i _ => iG i
    _ = ∑ i ∈ Finset.range N, sphericalEigenvalue 6 (2 * i + 1) * ‖ψ i‖ ^ 2 :=
        Finset.sum_congr rfl fun i hi => by
          rw [integral_congr_ae (Filter.Eventually.of_forall
              fun ξ : sphere (0 : 𝔼 6) 1 =>
              gradInner_comm (homExt fun x => ∑ j ∈ Finset.range N, ev j x) (homExt (ev i))
                (ξ : 𝔼 6)),
            integral_gradInner_eigen (hes i) hys
              (fun ξ => by rw [← hevd]; exact
                laplacian_homExt_harmonicPoly 6 (2 * i + 1) (P i) (hP i) (hP' i) ξ ξ.2),
            hself i hi]

/-- A test field whose energy is the weighted component mass and whose Dirichlet pairing
with each linear coordinate is the sum of the two neighbouring directional steps. -/
theorem exists_test_function {N : ℕ} {ψ : ℕ → 𝓛 6}
    (hψ : ∀ i, ψ i ∈ sphericalHarmonic 6 (2 * i + 1)) :
    ∃ y : (𝔼 6) → ℝ, ContDiffOn ℝ ∞ (homExt y) {0}ᶜ ∧
      (∫ ξ, gradNormSq (homExt y) ξ ∂(sphereMeasure (𝔼 6))
        = ∑ i ∈ Finset.range N, sphericalEigenvalue 6 (2 * i + 1) * ‖ψ i‖ ^ 2) ∧
      (∀ (w : (𝔼 6) → ℝ) (a : 𝔼 6), ContDiffOn ℝ ∞ (homExt w) {0}ᶜ →
        ∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ)) (homExt y) ξ ∂(sphereMeasure (𝔼 6))
          = ∑ i ∈ Finset.range N,
            ((2 * (i : ℝ) + 6)
                * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i) fun ξ => w ξ), ψ i⟫
              - (2 * (i : ℝ) + 1)
                * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i + 2) fun ξ => w ξ),
                    ψ i⟫)) := by
  choose P hP hP' hψP using fun i => exists_harmonicPoly_of_mem (hψ i)
  refine ⟨fun x => ∑ i ∈ Finset.range N, MvPolynomial.eval (fun j => x j) (P i), ?_, ?_, ?_⟩
  · exact ContDiffOn.sum fun i _ => contDiffOn_homExt_evalPoly 6 (P i)
  · exact test_energy hP hP' hψ hψP
  · exact fun w a hw => test_pairing hP hP' hψ hψP hw a

end HarmonicMap
