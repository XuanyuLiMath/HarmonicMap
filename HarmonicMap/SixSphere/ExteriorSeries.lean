module

public import HarmonicMap.SixSphere.CouplingScalar
public import HarmonicMap.SixSphere.EvenWeighted
public import HarmonicMap.SixSphere.ExteriorDegree
public import HarmonicMap.SixSphere.ExteriorWedge

/-!
# Bessel's inequality for `p ∧ V` and `V · p`, and the degree-zero balance

`main.tex` lines 3156–3238. The projection of `p ∧ V` onto the odd degree `2 i + 1` is the sum of
those of `u_{2i} ∧ V` and of `u_{2i+2} ∧ V`; the same holds for `V · p`. The finite sums of the
squared norms are at most the masses. For degree zero the balance of the raised masses is proved
separately.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- Finite Bessel inequality for the projections onto the degrees `2 i + 1`. -/
theorem sum_normSq_harmonicProj_odd_le {g : (𝔼 6) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set (𝔼 6))) (N : ℕ) :
    ∑ i ∈ Finset.range N, ‖harmonicProj 6 (2 * i + 1) fun ξ => g ξ‖ ^ 2
      ≤ ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have h1 := sphere_l2_parseval 6 g hg
  simp only [Real.norm_eq_abs, sq_abs] at h1
  have h2 := sum_le_hasSum ((Finset.range N).image fun i => 2 * i + 1)
    (fun j _ => harmonicComponentSq_nonneg 6 j g) h1
  rw [Finset.sum_image fun i _ j _ hij => by simpa using hij] at h2
  simpa only [harmonicComponentSq_eq_normSq] using h2

/-- The classes of the coordinates of the even part, with their steps to odd degrees. -/
theorem exists_evenPart_classes (hu : IsSmoothLink 6 k u) :
    ∃ G : Fin (k + 1) → 𝓛 6,
      (∀ α, (fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ α) =ᵐ[sphereMeasure (𝔼 6)] G α) ∧
      ∀ (V : (𝔼 6) →L[ℝ] 𝔼 k) (i : ℕ) (β α : Fin (k + 1)),
        tensorStep (2 * i + 1) V G β α
          = tensorStep (2 * i + 1) V
            (fun γ => componentClass (2 * i) u γ + componentClass (2 * i + 2) u γ) β α := by
  have hm : ∀ α, MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => evenPart u ξ α) 2 (sphereMeasure (𝔼 6)) :=
    fun α => memLp_sphere_of_continuousOn_homExt 6 (fun ξ => evenPart u ξ α)
      (contDiffOn_homExt_evenPart_coord hu α).continuousOn
  refine ⟨fun α => (hm α).toLp _, fun α => (hm α).coeFn_toLp.symm, fun V i β α => ?_⟩
  have hp : ∀ j, Even j → (sphericalHarmonic 6 j).starProjection ((hm α).toLp _)
      = componentClass j u α := fun j hj => by
    rw [← harmonicProj_of_ae_eq (hm α).coeFn_toLp.symm, componentClass]
    have h1 := harmonicProj_evenPart (contDiffOn_homExt_coord hu α) j
    rw [ite_eq_left hj] at h1
    rw [← h1]
    congr 1
  rw [tensorStep, tensorStep, map_add, dirStep_eq_neighbours (2 * i), hp _ (even_two_mul i),
    hp _ ⟨i + 1, by ring⟩]

/-- The sums over the odd degrees are at most the masses of `p ∧ v` and of `V · p`. -/
theorem even_bessel (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u) (N : ℕ) :
    firstHarmonicMass u * (∑ i ∈ Finset.range N,
        ∑ p, ‖wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) p
          + wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i + 2) u) p‖ ^ 2)
        ≤ evenWedgeMass u ∧
      ∑ i ∈ Finset.range N,
        ‖contractStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u)
          + contractStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i + 2) u)‖ ^ 2
        ≤ evenContractionMass u := by
  obtain ⟨G, hG, ht⟩ := exists_evenPart_classes hu
  have hc := fun α => contDiffOn_homExt_evenPart_coord hu α
  have cp := continuous_evenPart_sphere hu
  have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have hL : ∀ (L : (𝔼 6) →L[ℝ] 𝔼 k) (α : Fin (k + 1)),
      ContDiffOn ℝ ∞ (homExt fun ξ => L ξ α) ({0}ᶜ : Set (𝔼 6)) := fun L α =>
    contDiffOn_homExt_clm ((EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ).comp L)
  constructor
  · have hA : firstHarmonic u = √(firstHarmonicMass u) • normalizedHarmonic u :=
      firstHarmonic_eq_smul u hs
    have hsm : ∀ p : Fin (k + 1) × Fin (k + 1),
        ContDiffOn ℝ ∞ (homExt fun ξ => bivector (evenPart u ξ) (firstHarmonic u ξ) p)
          ({0}ᶜ : Set (𝔼 6)) := fun p =>
      (((hc p.1).mul (hL _ p.2)).sub ((hc p.2).mul (hL _ p.1))).div_const (√2)
    have h1 : ∀ p : Fin (k + 1) × Fin (k + 1), firstHarmonicMass u * ∑ i ∈ Finset.range N,
        ‖wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) p
          + wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i + 2) u) p‖ ^ 2
        ≤ ∫ ξ, bivector (evenPart u ξ) (firstHarmonic u ξ) p ^ 2 ∂(sphereMeasure (𝔼 6)) := by
      intro p
      refine le_trans (le_of_eq ?_) (sum_normSq_harmonicProj_odd_le (hsm p) N)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h2 := harmonicProj_bivector (2 * i + 1) (firstHarmonic u) hG p
      have h3 : wedgeStep (2 * i + 1) (normalizedHarmonic u) G p
          = wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) p
            + wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i + 2) u) p := by
        rw [← wedgeStep_add, wedgeStep, wedgeStep, ht, ht]
      rw [h2, hA, wedgeStep_smul_clm, h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt hs.le]
    have h4 : evenWedgeMass u = ∑ p, ∫ ξ, bivector (evenPart u ξ) (firstHarmonic u ξ) p ^ 2
        ∂(sphereMeasure (𝔼 6)) := by
      have h5 : ∀ p : Fin (k + 1) × Fin (k + 1), Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          bivector (evenPart u ξ) (firstHarmonic u ξ) p ^ 2) (sphereMeasure (𝔼 6)) := fun p =>
        integrable_sphere_of_continuous 6 _
          ((continuous_sphere_restrict (hsm p).continuousOn).pow 2)
      rw [evenWedgeMass, ← integral_finsetSum _ fun p _ => h5 p]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
        change ‖bivector (evenPart u ξ) (firstHarmonic u ξ)‖ ^ 2 = _
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun p _ => by rw [Real.norm_eq_abs, sq_abs])
    rw [h4, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => h1 p
  · have hsm : ContDiffOn ℝ ∞ (homExt (evenContraction u)) ({0}ᶜ : Set (𝔼 6)) := by
      have h1 : evenContraction u
          = fun ξ => ∑ α, normalizedHarmonic u ξ α * evenPart u ξ α := by
        funext ξ
        rw [evenContraction, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun α _ => by
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [h1]
      exact ContDiffOn.sum fun α _ => (hL _ α).mul (hc α)
    refine le_trans (le_of_eq ?_) (sum_normSq_harmonicProj_odd_le hsm N)
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := harmonicProj_contract (2 * i + 1) (normalizedHarmonic u) hG
    have h3 : contractStep (2 * i + 1) (normalizedHarmonic u) G
        = contractStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u)
          + contractStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i + 2) u) := by
      rw [← contractStep_add, contractStep, contractStep]
      exact Finset.sum_congr rfl fun α _ => ht _ _ _ _
    rw [← h3, ← h2]
    rfl

/-- `‖Π_1 (V · u_0)‖² = ∫ (V · ū)²`: the function `V · ū` is linear. -/
theorem raisedMass_zero_eq (hu : IsSmoothLink 6 k u) :
    raisedMass u 0 = ∫ ξ, ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
      ∂(sphereMeasure (𝔼 6)) := by
  obtain ⟨v, hv, hv1, -⟩ := exists_linear_mem (d := 6)
    ((normalizedHarmonic u).adjoint (sphereAverage u))
  have h1 : (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (⟪normalizedHarmonic u (ξ : 𝔼 6), harmonicPart u 0 ξ⟫ : ℝ)) =ᵐ[sphereMeasure (𝔼 6)] v := by
    filter_upwards [harmonicPart_zero hu, hv1] with ξ h2 h3
    rw [h2, h3, ContinuousLinearMap.adjoint_inner_right]
  have h2 : raisedMass u 0 = ‖v‖ ^ 2 := by
    rw [raisedMass, harmonicProj_of_ae_eq h1, Submodule.starProjection_eq_self_iff.mpr hv]
  rw [h2, ← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hv1 hv1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
    change ⟪(ξ : 𝔼 6), (normalizedHarmonic u).adjoint (sphereAverage u)⟫
        * ⟪(ξ : 𝔼 6), (normalizedHarmonic u).adjoint (sphereAverage u)⟫
      = ⟪normalizedHarmonic u (ξ : 𝔼 6), sphereAverage u⟫ ^ 2
    rw [ContinuousLinearMap.adjoint_inner_right, sq])

/-- The balance of the raised masses for degree zero. -/
theorem degree_balance_zero (u : (𝔼 6) → 𝔼 k) :
    raisedWedge u 0 + raisedMass u 0 = degreeMass u 0 - weightedMass u 0 := by
  have hz : ∀ α, componentClass 0 u α ∈ sphericalHarmonic 6 0 := fun α => harmonicProj_mem 6 0 _
  have ht : ∀ β α, tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) β α
      = sphereMul 6 ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1))
        (componentClass 0 u α) := fun β α =>
    ((sphereMul_zero_dirStep _ 0 (hz α) (hz α)).1).symm
  have hi : ∀ β α β' α', (((6 : ℕ) : ℝ) + 1)
      * ⟪tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) β α,
        tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) β' α'⟫
      = ⟪(normalizedHarmonic u).adjoint (EuclideanSpace.single β 1),
          (normalizedHarmonic u).adjoint (EuclideanSpace.single β' 1)⟫
        * ⟪componentClass 0 u α, componentClass 0 u α'⟫ := fun β α β' α' => by
    rw [ht, ht]
    exact (sphereMul_zero_dirStep _ _ (hz α) (hz α')).2
  have hsym : ∀ β α, ⟪tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) β α,
        tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) α β⟫
      = ⟪tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) α α,
        tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) β β⟫ := fun β α => by
    have h1 := hi β α α β
    have h2 := hi α α β β
    rw [real_inner_comm ((normalizedHarmonic u).adjoint (EuclideanSpace.single α 1)) _] at h1
    have h3 : (((6 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    exact mul_left_cancel₀ h3 (h1.trans h2.symm)
  have hw := sum_inner_wedge
    (fun β α => tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) β α)
    (fun β α => tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) β α)
  have h1 : raisedWedge u 0
      = (∑ β, ∑ α, ‖tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) β α‖ ^ 2)
        - ∑ β, ∑ α, ⟪tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) β α,
            tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) α β⟫ := by
    simp only [real_inner_self_eq_norm_sq] at hw
    exact hw
  have h2 : raisedMass u 0
      = ∑ β, ∑ α, ⟪tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) β α,
            tensorStep 1 (normalizedHarmonic u) (componentClass 0 u) α β⟫ := by
    rw [raisedMass_eq, contractStep, ← real_inner_self_eq_norm_sq, sum_inner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun β _ => (hsym β α).symm
  rw [h1, h2, sub_add_cancel, weightedMass_eq, sub_sub_cancel]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by rw [ht]

end HarmonicMap
