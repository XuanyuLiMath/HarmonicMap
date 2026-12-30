module

public import HarmonicMap.SixSphere.SelfG18Length

/-!
# The weighted even mean without mixed slices

III.1.26, `main.tex` lines 10158–10175. Repeat the splitting of
`normSq_weightedEvenMean_le` but estimate only the reflection-even
part of each quadratic in the singular frame.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}
    {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {S : 𝓛 →ₗᵢ[ℝ] 𝓛}

/-- (EM2) with the reflected quadratic classes in the one-index sum. -/
theorem self_g_eighteen_em_two (hu : IsSmoothLink 6 6 u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (he : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : 𝓛, ∀ g : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => g ξ) →
      ⇑(S φ) =ᵐ[μ] fun ξ => g (R ξ))
    (hS : ∀ φ ∈ sphericalHarmonic 6 2, S φ ∈ sphericalHarmonic 6 2) :
    let p := fun α => (2 : ℝ)⁻¹ • (componentClass 2 u α + S (componentClass 2 u α))
    14 * ‖weightedEvenMean u‖ ^ 2 ≤
      1.2 * (9 / 2 * ∑ α, ∑ i, x i * ‖dirStep 6 1 (e i) (p α)‖ ^ 2) +
        21 * lengthVariance x 1 * ((linkEnergy u - 6) * (sixHarmonics u x).U) := by
  intro p
  choose T h hT using fun α => (exists_quadraticSplit_evenPart hu α).2
  have hθ := (degreeMass_two_eq_quadratic hu hs ht x hT)
  have cid : Continuous fun ξ : 𝕊 => (ξ : 𝔼) := continuous_subtype_val
  have cφ : Continuous fun ξ : 𝕊 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp cid).norm
  have ch : ∀ α, Continuous fun ξ : 𝕊 => h α ξ := fun α =>
    continuous_sphere_restrict (hT α).smooth.continuousOn
  -- the quadratic part and the rest of one coordinate
  have hA (α) : 64 * (∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), T α ξ⟫ ∂μ) ^ 2 ≤
      81 / 4 * ∑ i, x i * ‖dirStep 6 1 (e i) (p α)‖ ^ 2 := by
    have hα : componentClass 2 u α ∈ sphericalHarmonic 6 2 := harmonicProj_mem _ _ _
    have hα' : p α ∈ sphericalHarmonic 6 2 := Submodule.smul_mem _ _
      (Submodule.add_mem _ hα (hS _ hα))
    have hx : ⇑(componentClass 2 u α) =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), T α ξ⟫ := by
      have k1 := (hT α).harmonicProj_two (exists_quadraticSplit_evenPart hu α).1
      have k2 := harmonicProj_evenPart (contDiffOn_homExt_coord hu α) 2
      have k3 : (fun ξ : 𝕊 => evenPart u ξ α)
          = fun ξ : 𝕊 => 1 / 2 * (u ξ α + u (-ξ) α) := by
        funext ξ; simp [evenPart, mul_add]
      rw [ite_eq_left even_two] at k2
      rw [k3, k2] at k1
      exact k1
    have heq : (∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), T α ξ⟫ ∂μ) =
        ∫ ξ, ‖normalizedHarmonic u ξ‖ * componentClass 2 u α ξ ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hx] with ξ hξ
      rw [hξ]
    rw [heq, self_g_eighteen_length_pair hF hs he ha]
    exact self_g_eighteen_weighted hF hs hα'
  have hR : ∀ α, (∫ ξ, ‖normalizedHarmonic u ξ‖ * h α ξ ∂μ) ^ 2
      ≤ 1 / 4 * lengthVariance x 1 * ∫ ξ, h α ξ ^ 2 ∂μ := fun α => by
    rw [(length_moments hF hs).2.2.2.1 1]
    exact (hT α).sq_integral_norm_mul_rest_le (normalizedHarmonic u)
  have hw : ∀ α, weightedEvenMean u α
      = (∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), T α ξ⟫ ∂μ)
        + ∫ ξ, ‖normalizedHarmonic u ξ‖ * h α ξ ∂μ := fun α => by
    have k1 : Integrable (fun ξ : 𝕊 =>
        ‖normalizedHarmonic u ξ‖ • (evenPart u ξ - sphereAverage u)) μ :=
      integrable_sphere_of_continuous 6 _
        (cφ.smul ((continuous_evenPart_sphere hu).sub continuous_const))
    have k2 := (EuclideanSpace.proj (𝕜 := ℝ) α).integral_comp_comm k1
    have j1 : Integrable (fun ξ : 𝕊 =>
        ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), T α ξ⟫) μ :=
      integrable_sphere_of_continuous 6 _ (cφ.mul (continuous_sphere_quadratic (T α)))
    have j2 : Integrable (fun ξ : 𝕊 => ‖normalizedHarmonic u ξ‖ * h α ξ)
        μ := integrable_sphere_of_continuous 6 _ (cφ.mul (ch α))
    rw [← integral_add j1 j2]
    refine Eq.trans k2.symm (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
    change ‖normalizedHarmonic u ξ‖ * (evenPart u ξ α - sphereAverage u α) = _
    have k3 : evenPart u ξ α = sphereAverage u α + ⟪(ξ : 𝔼), T α ξ⟫ + h α ξ := (hT α).eq ξ
    rw [k3]
    ring
  -- the masses of the rests add up to `t U`
  have hH : ∑ α, ∫ ξ, h α ξ ^ 2 ∂μ
      = (linkEnergy u - 6) * (sixHarmonics u x).U := by
    rw [(reducedScalar_relations hu x hs ht).2.1, hθ.1]
    have k1 : ∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ
        = ∑ α, ∫ ξ, evenPart u ξ α ^ 2 ∂μ := by
      have j1 : ∀ α, Integrable (fun ξ : 𝕊 => evenPart u ξ α ^ 2)
          μ := fun α => integrable_sphere_of_continuous 6 _
        (((EuclideanSpace.proj α : 𝔼 →L[ℝ] ℝ).continuous.comp
          (continuous_evenPart_sphere hu)).pow 2)
      rw [← integral_finsetSum _ fun α _ => j1 α]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
        EuclideanSpace.real_norm_sq_eq _)
    rw [k1, Finset.sum_congr rfl fun α _ => (hT α).integral_sq, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← EuclideanSpace.real_norm_sq_eq]
    ring
  rw [← hH, EuclideanSpace.real_norm_sq_eq, ← mul_assoc (1.2 : ℝ),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [hw α]
  have k1 := hA α
  have k2 := hR α
  set a := ∫ ξ, ‖normalizedHarmonic u ξ‖ * ⟪(ξ : 𝔼), T α ξ⟫ ∂μ
  set b := ∫ ξ, ‖normalizedHarmonic u ξ‖ * h α ξ ∂μ
  have k3 : (a + b) ^ 2 ≤ 1.2 * a ^ 2 + 6 * b ^ 2 := by nlinarith [sq_nonneg (a - 5 * b)]
  linarith only [k1, k2, k3, sq_nonneg a]

end HarmonicMap
