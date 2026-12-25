module

public import P2.Work_e3t

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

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

end HarmonicMap
