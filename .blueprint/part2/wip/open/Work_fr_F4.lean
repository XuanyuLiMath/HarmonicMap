module

public import P2.Work_fr_F2
public import HarmonicMap.Link.Stress

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- `∑ x_i ⟨ξ, e_i⟩² = |V ξ|²`. -/
theorem sum_x_inner_sq {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ξ : 𝔼 6) :
    ∑ i, x i * ⟪ξ, e i⟫ ^ 2 = ‖normalizedHarmonic u ξ‖ ^ 2 := by
  have h := inner_normalizedHarmonic_sourceDiag hF hs (fun _ => 1) (fun _ => 1) ξ
  rw [sourceDiag_const, one_smul, real_inner_self_eq_norm_sq] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The stress identity for a frame vector: `2 G_i + 5 ∫ |∇u|² ⟨ξ,e_i⟩² = E`. -/
theorem conformalField_stress_basis (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6))
    (i : Fin 7) :
    2 * (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 5 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = linkEnergy u := by
  have h := conformalField_stress (d := 6) hu hharm (e i)
  rw [e.norm_eq_one i, one_pow, one_mul] at h
  rw [linkEnergy, ← h]
  norm_num

/-- **(F4)** `∑ G_i = E`. -/
theorem sum_integral_normSq_conformalField (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) :
    ∑ i, ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = linkEnergy u := by
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have hcross : ∑ i, ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6))
      = linkEnergy u := by
    have hint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) (sphereMeasure (𝔼 6)) := fun i =>
      integrable_sphere_of_continuous 6 _
        (ce.mul ((continuous_subtype_val.inner continuous_const).pow 2))
    rw [← integral_finsetSum _ fun i _ => hint i]
    have e1 : ∀ ξ : sphere (0 : 𝔼 6) 1, ∑ i, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
        = gradNormSq (homExt u) ξ := fun ξ => by
      rw [← Finset.mul_sum, e.sum_sq_inner_left, mem_sphere_zero_iff_norm.mp ξ.2, one_pow, mul_one]
    rw [integral_congr_ae (Filter.Eventually.of_forall e1), linkEnergy]
  have hs : ∑ i, (2 * (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 5 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∑ _i : Fin 7, linkEnergy u :=
    Finset.sum_congr rfl fun i _ => conformalField_stress_basis hu hharm e i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcross, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin] at hs
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hs
  linarith

/-- **(F4)** `∑ x_i G_i = E + 2.5 ∫ |∇u|² ζ`. -/
theorem sum_x_integral_normSq_conformalField {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ}
    (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    ∑ i, x i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      = linkEnergy u + 2.5 * ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ
          ∂(sphereMeasure (𝔼 6)) := by
  obtain ⟨_, _, hsum⟩ := normalized_frame hF hs
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ ^ 2 :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm.pow 2
  -- `∑ x_i ∫|∇u|²⟨ξ,e_i⟩² = ∫|∇u|²|Vξ|²`
  have hcross : ∑ i, x i * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2
        ∂(sphereMeasure (𝔼 6))
      = ∫ ξ, gradNormSq (homExt u) ξ * ‖normalizedHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have hint : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        x i * (gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2)) (sphereMeasure (𝔼 6)) := fun i =>
      (integrable_sphere_of_continuous 6 _
        (ce.mul ((continuous_subtype_val.inner continuous_const).pow 2))).const_mul _
    rw [show (∑ i, x i * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        = ∑ i, ∫ ξ, x i * (gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) ∂(sphereMeasure (𝔼 6))
        from Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm,
      ← integral_finsetSum _ fun i _ => hint i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [← sum_x_inner_sq hF hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  -- combine the stress identities with the weights
  have hint2 : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2) (sphereMeasure (𝔼 6)) := fun i =>
    integrable_sphere_of_continuous 6 _
      (ce.mul ((continuous_subtype_val.inner continuous_const).pow 2))
  have hw : ∑ i, x i * (2 * (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 5 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = ∑ i, x i * linkEnergy u :=
    Finset.sum_congr rfl fun i _ => by rw [conformalField_stress_basis hu hharm e i]
  have hexp : ∀ i, x i * (2 * (∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 5 * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
      = 2 * (x i * ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + 5 * (x i * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), e i⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => hexp i, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hcross, ← Finset.sum_mul, hsum] at hw
  -- `∫|∇u|²|Vξ|² = E - ∫|∇u|² ζ`
  have icg : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ ce
  have icV : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt u) ξ * ‖normalizedHarmonic u ξ‖ ^ 2) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (ce.mul cV)
  have hld : ∫ ξ, gradNormSq (homExt u) ξ * lengthDefect u ξ ∂(sphereMeasure (𝔼 6))
      = linkEnergy u - ∫ ξ, gradNormSq (homExt u) ξ * ‖normalizedHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (𝔼 6)) := by
    rw [linkEnergy, ← integral_sub icg icV]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [lengthDefect]; ring
  linarith