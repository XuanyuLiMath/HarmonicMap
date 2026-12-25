module

public import P2.Work_T2
public import P2.Work_T5
public import P2.Work_T7
public import HarmonicMap.Sphere.Parseval

/-!
# T8 : the weighted masses as array quantities
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- Integrability of a sum of products of two `L²` families. -/
private theorem integrable_sum_mul (G G' : Fin (k + 1) → 𝓛 6) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ α, G α ξ * G' α ξ) (sphereMeasure (𝔼 6)) :=
  integrable_finsetSum _ fun α _ =>
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (G α) (G' α)).congr
      (Filter.Eventually.of_forall fun ξ => by
        show (⟪G α ξ, G' α ξ⟫ : ℝ) = G α ξ * G' α ξ
        rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- **T8.** `M'_j = n_j - ∑_{β α} ‖Vᵗε_β (u_j)_α‖²`. -/
theorem weightedMass_eq (j : ℕ) :
    weightedMass u j
      = degreeMass u j
        - ∑ β, ∑ α, ‖sphereMul 6 ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1))
            (componentClass j u α)‖ ^ 2 := by
  obtain ⟨hT2a, hT2b, hT2c⟩ :=
    integral_normSq_clm_mul (normalizedHarmonic u) (componentClass j u) (componentClass j u)
  have hpt : (fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ * ‖harmonicPart u j ξ‖ ^ 2)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ =>
        (∑ α, componentClass j u α ξ * componentClass j u α ξ)
          - ‖normalizedHarmonic u ξ‖ ^ 2 * ∑ α, componentClass j u α ξ * componentClass j u α ξ := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    show lengthDefect u ξ * ‖harmonicPart u j ξ‖ ^ 2
        = (∑ α, componentClass j u α ξ * componentClass j u α ξ)
          - ‖normalizedHarmonic u ξ‖ ^ 2 * ∑ α, componentClass j u α ξ * componentClass j u α ξ
    have hnorm : ‖harmonicPart u j ξ‖ ^ 2
        = ∑ α, componentClass j u α ξ * componentClass j u α ξ := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun α _ => ?_
      show ‖componentClass j u α ξ‖ ^ 2 = componentClass j u α ξ * componentClass j u α ξ
      rw [Real.norm_eq_abs, sq_abs, pow_two]
    rw [hnorm]
    show (1 - ‖normalizedHarmonic u ξ‖ ^ 2)
        * (∑ α, componentClass j u α ξ * componentClass j u α ξ)
      = (∑ α, componentClass j u α ξ * componentClass j u α ξ)
        - ‖normalizedHarmonic u ξ‖ ^ 2 * ∑ α, componentClass j u α ξ * componentClass j u α ξ
    ring
  rw [weightedMass, integral_congr_ae hpt, integral_sub (integrable_sum_mul (componentClass j u)
    (componentClass j u)) hT2b, hT2c, hT2a, degreeMass_eq]
  simp only [real_inner_self_eq_norm_sq]

/-- **T8.** `N'_j = -(∑_p ⟪W_j^+, W_{j+2}^+⟫ + ⟪d_j^+, d_{j+2}^+⟫)`. -/
theorem weightedPair_eq (j : ℕ) :
    weightedPair u j
      = -((∑ p, ⟪wedgeStep (j + 1) (normalizedHarmonic u) (componentClass j u) p,
              wedgeStep (j + 1) (normalizedHarmonic u) (componentClass (j + 2) u) p⟫)
        + ⟪contractStep (j + 1) (normalizedHarmonic u) (componentClass j u),
            contractStep (j + 1) (normalizedHarmonic u) (componentClass (j + 2) u)⟫) := by
  obtain ⟨hT2a, hT2b, hT2c⟩ :=
    integral_normSq_clm_mul (normalizedHarmonic u) (componentClass j u) (componentClass (j + 2) u)
  have hmem : ∀ α, componentClass j u α ∈ sphericalHarmonic 6 j := fun α => harmonicProj_mem 6 j _
  have hmem2 : ∀ α, componentClass (j + 2) u α ∈ sphericalHarmonic 6 (j + 2) :=
    fun α => harmonicProj_mem 6 (j + 2) _
  have hzero : (∫ ξ, ∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ
      ∂(sphereMeasure (𝔼 6))) = 0 := by
    rw [hT2c]
    exact Finset.sum_eq_zero fun α _ =>
      sphericalHarmonic_orthogonalFamily 6 (by omega : j ≠ j + 2) ⟨_, hmem α⟩ ⟨_, hmem2 α⟩
  have hBridge : (∑ β, ∑ α,
      ⟪sphereMul 6 ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1))
          (componentClass j u α),
        sphereMul 6 ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1))
          (componentClass (j + 2) u α)⟫)
      = ∑ β, ∑ α, ⟪tensorStep (j + 1) (normalizedHarmonic u) (componentClass j u) β α,
          tensorStep (j + 1) (normalizedHarmonic u) (componentClass (j + 2) u) β α⟫ :=
    Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
      (inner_dirStep_cross ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1))
        ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1)) (hmem α) (hmem2 α)).symm
  have hpt : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        lengthDefect u ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ =>
        (∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ)
          - ‖normalizedHarmonic u ξ‖ ^ 2
            * ∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    show lengthDefect u ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫
        = (∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ)
          - ‖normalizedHarmonic u ξ‖ ^ 2
            * ∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ
    have hinner : (⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ : ℝ)
        = ∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    rw [hinner]
    show (1 - ‖normalizedHarmonic u ξ‖ ^ 2)
        * (∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ)
      = (∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ)
        - ‖normalizedHarmonic u ξ‖ ^ 2
          * ∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ
    ring
  rw [weightedPair, integral_congr_ae hpt,
    integral_sub (integrable_sum_mul (componentClass j u) (componentClass (j + 2) u)) hT2b,
    hzero, hT2a, hBridge, tensorStep_cross j (normalizedHarmonic u) hmem hmem2, zero_sub]

end HarmonicMap
