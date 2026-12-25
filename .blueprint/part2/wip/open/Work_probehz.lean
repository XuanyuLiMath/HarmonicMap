module

public import P2.QuadraticPart

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {y : (𝔼 6) → ℝ} {β : ℝ} {T : (𝔼 6) →L[ℝ] 𝔼 6} {h : (𝔼 6) → ℝ}

theorem probe_hzsq (hs : QuadraticSplit y β T h) {G : ℝ}
    (hG2 : G ^ 2 = ∫ ξ, ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 6))) :
    (∫ ξ, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2 ∂(sphereMeasure (𝔼 6))) = β ^ 2 + G ^ 2 := by
  have cq := continuous_sphere_quadratic T
  have iq : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ))
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ cq
  have iq2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), T ξ⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (cq.pow 2)
  have iz1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * ⟪(ξ : 𝔼 6), T ξ⟫)
      (sphereMeasure (𝔼 6)) := iq.const_mul (2 * β)
  have iz : Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => 2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2)
      (sphereMeasure (𝔼 6)) := iz1.add iq2
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1, (β + ⟪(ξ : 𝔼 6), T ξ⟫) ^ 2
      = β ^ 2 + (2 * β * ⟪(ξ : 𝔼 6), T ξ⟫ + ⟪(ξ : 𝔼 6), T ξ⟫ ^ 2) := fun ξ => by ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add (integrable_const (β ^ 2)) iz, integral_add iz1 iq2,
    integral_const, probReal_univ, integral_const_mul, hs.mean, ← hG2]
  simp

end HarmonicMap
