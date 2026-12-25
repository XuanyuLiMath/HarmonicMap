module

public import P2.Work_T
public import HarmonicMap.Analysis.L2Parseval

/-!
# T2 : the weighted square integral
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {d k : ℕ}

/-- Integrability of a product of two `L²` classes. -/
private theorem integrable_coeFn_mul (φ ψ : 𝓛 d) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => φ ξ * ψ ξ) (sphereMeasure (𝔼 d)) :=
  (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) φ ψ).congr
    (Filter.Eventually.of_forall fun ξ => by simp only [RCLike.inner_apply, conj_trivial]; ring)

/-- **T2.** The weighted square integral over the frame directions. -/
theorem integral_normSq_clm_mul (V : (𝔼 d) →L[ℝ] 𝔼 k) (G G' : Fin (k + 1) → 𝓛 d) :
    (∫ ξ, ‖V ξ‖ ^ 2 * ∑ α, G α ξ * G' α ξ ∂(sphereMeasure (𝔼 d))
        = ∑ β, ∑ α, ⟪sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G α),
          sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G' α)⟫)
      ∧ Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ‖V ξ‖ ^ 2 * ∑ α, G α ξ * G' α ξ)
          (sphereMeasure (𝔼 d))
      ∧ (∫ ξ, ∑ α, G α ξ * G' α ξ ∂(sphereMeasure (𝔼 d)) = ∑ α, ⟪G α, G' α⟫) := by
  have hprod : ∀ β α, Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G α) ξ
        * sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G' α) ξ) (sphereMeasure (𝔼 d)) :=
    fun β α => integrable_coeFn_mul _ _
  have hco : ∀ (H : Fin (k + 1) → 𝓛 d), ∀ᵐ ξ ∂(sphereMeasure (𝔼 d)), ∀ (β α : Fin (k + 1)),
      sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (H α) ξ
        = ⟪(ξ : 𝔼 d), V.adjoint (EuclideanSpace.single β 1)⟫ * H α ξ := fun H => by
    rw [ae_all_iff]; intro β; rw [ae_all_iff]; intro α
    filter_upwards [coeFn_sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (H α)] with ξ h
    exact h
  have hpt : (fun ξ : sphere (0 : 𝔼 d) 1 => ‖V ξ‖ ^ 2 * ∑ α, G α ξ * G' α ξ)
      =ᵐ[sphereMeasure (𝔼 d)] fun ξ => ∑ β, ∑ α,
        sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G α) ξ
          * sphereMul d (V.adjoint (EuclideanSpace.single β 1)) (G' α) ξ := by
    filter_upwards [hco G, hco G'] with ξ hξ hξ'
    have hnorm : ‖(V ξ : 𝔼 k)‖ ^ 2
        = ∑ β, ⟪(ξ : 𝔼 d), V.adjoint (EuclideanSpace.single β 1)⟫ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [clm_apply_eq_inner_adjoint, Real.norm_eq_abs, sq_abs]
    simp only [hξ, hξ']
    rw [hnorm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_congr_ae hpt,
      integral_finsetSum _ fun β _ => integrable_finsetSum _ fun α _ => hprod β α]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_finsetSum _ fun α _ => hprod β α]
    exact Finset.sum_congr rfl fun α _ =>
      (inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm
  · exact (integrable_finsetSum _ fun β _ => integrable_finsetSum _ fun α _ => hprod β α).congr
      hpt.symm
  · rw [integral_finsetSum _ fun α _ => integrable_coeFn_mul (G α) (G' α)]
    exact Finset.sum_congr rfl fun α _ =>
      (inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm

end HarmonicMap
