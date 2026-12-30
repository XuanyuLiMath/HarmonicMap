module

public import HarmonicMap.SixSphere.SelfDEWeighted

/-!
# Weighted even mean with all off-diagonal entries omitted

III.3A.1, `main.tex` lines 11807–11875. Use the quadratic and remainder
split of (EM2) from `SelfG18EMTwo`. In every target component the
quadratic estimate uses only the diagonal of the chosen operator.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {u : 𝔼 → 𝔼} {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ}

/-- Weighted mean estimate in the original normalization of the quadratic splitting. -/
theorem self_de_em (hu : IsSmoothLink 6 6 u)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {T : Fin 7 → 𝔼 →L[ℝ] 𝔼} {h : Fin 7 → 𝔼 → ℝ}
    (hT : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (T α) (h α)) :
    14 * ‖weightedEvenMean u‖ ^ 2 ≤
      1.2 * (2 / 63 * ∑ α, ∑ i, x i * ⟪T α (e i), e i⟫ ^ 2) +
        21 * lengthVariance x 1 * ((linkEnergy u - 6) * (sixHarmonics u x).U) := by
  have hθ := (degreeMass_two_eq_quadratic hu hs ht x hT)
  have cid : Continuous fun ξ : 𝕊 => (ξ : 𝔼) := continuous_subtype_val
  have cφ : Continuous fun ξ : 𝕊 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp cid).norm
  have ch : ∀ α, Continuous fun ξ : 𝕊 => h α ξ := fun α =>
    continuous_sphere_restrict (hT α).smooth.continuousOn
  have hA (α : Fin 7) := self_de_weighted hF hs (hT α)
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
