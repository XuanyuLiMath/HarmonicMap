module

public import P2.Work_D12c

open MeasureTheory Metric Filter
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}
  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}

/-- Pointwise bound: `(a_* (V·p))² ≤ ‖w - a_* V‖²`. -/
theorem even_contraction_pointwise (hu : IsSmoothLink 6 k u) (b : ℝ) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere 0 1) :
    (b * evenContraction u ξ) ^ 2 ≤ ‖weightedOdd u ξ - b • normalizedHarmonic u ξ‖ ^ 2 := by
  have hzp : (⟪weightedOdd u ξ, evenPart u ξ⟫ : ℝ) = 0 := by
    rw [weightedOdd, real_inner_smul_left, real_inner_comm, inner_evenPart_oddPart hu hξ, mul_zero]
  have heq : b * evenContraction u ξ
      = (⟪b • normalizedHarmonic u ξ - weightedOdd u ξ, evenPart u ξ⟫ : ℝ) := by
    rw [inner_sub_left, real_inner_smul_left, hzp, sub_zero, evenContraction]
  rw [heq]
  have hpnn : ‖evenPart u ξ‖ ^ 2 ≤ 1 := by
    have := normSq_evenPart_add_oddPart hu hξ; nlinarith [sq_nonneg ‖oddPart u ξ‖]
  have hcs := abs_real_inner_le_norm (b • normalizedHarmonic u ξ - weightedOdd u ξ) (evenPart u ξ)
  have hsq := mul_self_le_mul_self
    (abs_nonneg (⟪b • normalizedHarmonic u ξ - weightedOdd u ξ, evenPart u ξ⟫ : ℝ)) hcs
  have habs := sq_abs (⟪b • normalizedHarmonic u ξ - weightedOdd u ξ, evenPart u ξ⟫ : ℝ)
  have hnormeq : ‖b • normalizedHarmonic u ξ - weightedOdd u ξ‖ ^ 2
      = ‖weightedOdd u ξ - b • normalizedHarmonic u ξ‖ ^ 2 := by rw [norm_sub_rev]
  calc (⟪b • normalizedHarmonic u ξ - weightedOdd u ξ, evenPart u ξ⟫ : ℝ) ^ 2
      ≤ ‖b • normalizedHarmonic u ξ - weightedOdd u ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 := by
        rw [← habs]; nlinarith [hsq]
    _ ≤ ‖b • normalizedHarmonic u ξ - weightedOdd u ξ‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hpnn (sq_nonneg _)
    _ = ‖weightedOdd u ξ - b • normalizedHarmonic u ξ‖ ^ 2 := by rw [mul_one, hnormeq]

/-- `a_*² ‖V·p‖²-mass ≤ ∫ ‖w - a_* V‖²`. -/
theorem even_contraction_integral_bound (hu : IsSmoothLink 6 k u) (b : ℝ) :
    b ^ 2 * evenContractionMass u
      ≤ ∫ ξ, ‖weightedOdd u (ξ : 𝔼 6) - b • normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2
        ∂(sphereMeasure (𝔼 6)) := by
  have hECc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (evenContraction u (ξ : 𝔼 6)) ^ 2) := by
    simp only [evenContraction]
    exact ((((normalizedHarmonic u).continuous.comp continuous_subtype_val).inner
      (continuous_evenPart hu))).pow 2
  have hRc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ‖weightedOdd u (ξ : 𝔼 6) - b • normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2) :=
    (((continuous_weightedOdd hu).sub
      (((normalizedHarmonic u).continuous.comp continuous_subtype_val).const_smul b)).norm).pow 2
  have heq : b ^ 2 * evenContractionMass u
      = ∫ ξ, b ^ 2 * (evenContraction u (ξ : 𝔼 6)) ^ 2 ∂(sphereMeasure (𝔼 6)) :=
    (integral_const_mul (b ^ 2)
      (fun ξ : sphere (0 : 𝔼 6) 1 => (evenContraction u (ξ : 𝔼 6)) ^ 2)).symm
  rw [heq]
  refine integral_mono ((integrable_sphere_of_continuous 6 _ hECc).const_mul _)
    (integrable_sphere_of_continuous 6 _ hRc) fun ξ => ?_
  rw [show b ^ 2 * (evenContraction u (ξ : 𝔼 6)) ^ 2
      = (b * evenContraction u (ξ : 𝔼 6)) ^ 2 from by ring]
  exact even_contraction_pointwise hu b ξ.2

end HarmonicMap
