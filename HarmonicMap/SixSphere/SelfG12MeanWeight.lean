module

public import HarmonicMap.SixSphere.MeanCoupling
public import HarmonicMap.SixSphere.EvenWeighted

/-!
# Centered weight for the localized mean estimate

III.1.20, `main.tex` lines 9116–9132. Retain the scalar weight from
`sq_mean_pairing_le` before Cauchy–Schwarz, so that one can add the
six-axis weight and the rotation field to the same integral.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The scalar pairing in the mean estimate, represented with its exact variance. -/
theorem self_g_twelve_mean_weight_invariant {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ρ : ℝ) :
    let v := sphereAverage u
    ∃ g : 𝔼 → ℝ, (Continuous fun ξ : sphere (0 : 𝔼) 1 => g ξ) ∧
      (∫ ξ, (g ξ) ^ 2 ∂μ) = lengthVariance x ρ ∧
      (∫ ξ, g ξ * ⟪evenPart u ξ - v, v⟫ ∂μ) =
        2 * ρ * ⟪v, weightedEvenMean u⟫ + weightedPair u 0 ∧
      ∀ a b, ‖normalizedHarmonic u a‖ = ‖normalizedHarmonic u b‖ → g a = g b := by
  intro v
  have cu : Continuous fun ξ : sphere (0 : 𝔼) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cp := continuous_evenPart cu
  have cV : Continuous fun ξ : sphere (0 : 𝔼) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have cg : Continuous fun ξ : sphere (0 : 𝔼) 1 =>
      (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ) :=
    (cp.sub continuous_const).inner continuous_const
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ ξ, (‖normalizedHarmonic u (ξ : 𝔼)‖ - ρ) ^ 2
      ∂μ := ⟨_, rfl⟩
  have cq : Continuous fun ξ : sphere (0 : 𝔼) 1 => (‖normalizedHarmonic u ξ‖ - ρ) ^ 2 :=
    (cV.sub continuous_const).pow 2
  have hvar : lengthVariance x ρ
      = ∫ ξ, ((‖normalizedHarmonic u (ξ : 𝔼)‖ - ρ) ^ 2 - c) ^ 2 ∂μ := by
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
        ((‖normalizedHarmonic u (ξ : 𝔼)‖ - ρ) ^ 2) ^ 2) μ :=
      integrable_sphere_of_continuous 6 _ (cq.pow 2)
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
        2 * c * (‖normalizedHarmonic u (ξ : 𝔼)‖ - ρ) ^ 2) μ :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul cq)
    have i12 : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
        ((‖normalizedHarmonic u (ξ : 𝔼)‖ - ρ) ^ 2) ^ 2
          - 2 * c * (‖normalizedHarmonic u (ξ : 𝔼)‖ - ρ) ^ 2) μ := i1.sub i2
    have h : (fun ξ : sphere (0 : 𝔼) 1 =>
        ((‖normalizedHarmonic u (ξ : 𝔼)‖ - ρ) ^ 2 - c) ^ 2)
        = fun ξ : sphere (0 : 𝔼) 1 => (((‖normalizedHarmonic u (ξ : 𝔼)‖ - ρ) ^ 2) ^ 2
          - 2 * c * (‖normalizedHarmonic u (ξ : 𝔼)‖ - ρ) ^ 2) + c ^ 2 := by
      funext ξ; ring
    rw [h, integral_add i12 (integrable_const _), integral_sub i1 i2, integral_const_mul, ← hc,
      (length_moments hF hs).2.2.2.1 ρ, ← hc]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hpair : 2 * ρ * ⟪sphereAverage u, weightedEvenMean u⟫
      + ∫ ξ, lengthDefect u ξ * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫
          ∂μ
      = -∫ ξ, ((‖normalizedHarmonic u (ξ : 𝔼)‖ - ρ) ^ 2 - c)
          * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ ∂μ := by
    have i0 : Integrable (fun ξ : sphere (0 : 𝔼) 1 =>
        ‖normalizedHarmonic u (ξ : 𝔼)‖ • (evenPart u ξ - sphereAverage u))
        μ :=
      integrable_sphere_of_continuous 6 _ (cV.smul (cp.sub continuous_const))
    have h1 : ⟪sphereAverage u, weightedEvenMean u⟫
        = ∫ ξ, ‖normalizedHarmonic u (ξ : 𝔼)‖
            * ⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ ∂μ := by
      rw [weightedEvenMean, ← integral_inner i0]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [real_inner_smul_right, real_inner_comm (sphereAverage u)]
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼) 1 => 2 * ρ * (‖normalizedHarmonic u (ξ : 𝔼)‖
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ))) μ :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cV.mul cg))
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼) 1 => lengthDefect u ξ
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) μ :=
      integrable_sphere_of_continuous 6 _ ((continuous_const.sub (cV.pow 2)).mul cg)
    have i3 : Integrable (fun ξ : sphere (0 : 𝔼) 1 => (c - 1 - ρ ^ 2)
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) μ :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul cg)
    have i12 : Integrable (fun ξ : sphere (0 : 𝔼) 1 => 2 * ρ * (‖normalizedHarmonic u (ξ : 𝔼)‖
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) + lengthDefect u ξ
        * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)) μ :=
      i1.add i2
    have h2 : ∫ ξ, (c - 1 - ρ ^ 2) * (⟪evenPart u ξ - sphereAverage u, sphereAverage u⟫ : ℝ)
        ∂μ = 0 := by
      rw [integral_const_mul, (evenPart_mean hu).1, mul_zero]
    rw [h1, ← integral_const_mul, ← integral_add i1 i2, ← add_zero (∫ _, _ ∂_), ← h2,
      ← integral_add i12 i3, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [lengthDefect]
    ring
  rw [(weighted_degree_zero hu hF hs).2.1] at hpair
  refine ⟨fun ξ => -((‖normalizedHarmonic u ξ‖ - ρ) ^ 2 - c),
    (cq.sub continuous_const).neg, ?_, ?_, ?_⟩
  · simp only [neg_sq]
    exact hvar.symm
  · simp only [neg_mul, integral_neg]
    exact hpair.symm
  · intro a b h
    simp only [h]

/-- The scalar pairing in the mean estimate, represented with its exact variance. -/
theorem self_g_twelve_mean_weight {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ρ : ℝ) :
    let v := sphereAverage u
    ∃ g : 𝔼 → ℝ, (Continuous fun ξ : sphere (0 : 𝔼) 1 => g ξ) ∧
      (∫ ξ, (g ξ) ^ 2 ∂μ) = lengthVariance x ρ ∧
      (∫ ξ, g ξ * ⟪evenPart u ξ - v, v⟫ ∂μ) =
        2 * ρ * ⟪v, weightedEvenMean u⟫ + weightedPair u 0 := by
  obtain ⟨g, cg, hg, hp, -⟩ := self_g_twelve_mean_weight_invariant hu hF hs ρ
  exact ⟨g, cg, hg, hp⟩

end HarmonicMap
