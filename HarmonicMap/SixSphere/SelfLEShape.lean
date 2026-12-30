module

public import HarmonicMap.SixSphere.SelfLEMat
import Mathlib.Tactic.FunProp

/-!
# Projection preserves the linear matrix constraints

III.6B.1 of `main.tex`. The angular coefficients satisfy the
transpose and trace constraints at every height, as do their
projections and the remaining coefficients.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The trace of the projection is the projection of the trace. -/
theorem self_le_trace (a : 𝔼) (ha : ‖a‖ = 1) {S : ℝ → 𝕄}
    (hs : ContinuousOn S (Icc (-1) 1)) (t : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (selfLEMat ν S t).trace = selfLEProj ν (fun z => (S z).trace) t := by
  intro ν
  have h (i : Fin 6) : Integrable (fun t => S t i i) ν :=
    self_pair_integrable a ha (self_le_mat_entry hs i i)
  have hq : ContinuousOn (fun t : ℝ => t ^ 2 - 1 / 7) (Icc (-1) 1) := by fun_prop
  have g (i : Fin 6) : Integrable (fun t => (t ^ 2 - 1 / 7) * S t i i) ν :=
    self_pair_integrable a ha (hq.mul (self_le_mat_entry hs i i))
  simp only [selfLEMat, Matrix.trace, diag_apply, of_apply, selfLEProj,
    Finset.sum_add_distrib, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => h i), integral_finsetSum _ (fun i _ => g i),
    Finset.mul_sum]

/-- Removing the low modes preserves the trace-free symmetric and skew subspaces. -/
theorem self_le_shape (a : 𝔼) (ha : ‖a‖ = 1) {S N : ℝ → 𝕄}
    (hs : ContinuousOn S (Icc (-1) 1))
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t) (t : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := selfLEMat ν S t
    let Q := selfLEMat ν N t
    Pᵀ = P ∧ P.trace = 0 ∧ Qᵀ = -Q ∧
      (S t - P)ᵀ = S t - P ∧ (S t - P).trace = 0 ∧ (N t - Q)ᵀ = -(N t - Q) := by
  intro ν P Q
  have hs₀ (z : ℝ) (i j : Fin 6) : S z j i = S z i j :=
    congrArg (fun M : 𝕄 => M i j) (he z).1
  have hn₀ (z : ℝ) (i j : Fin 6) : N z j i = -N z i j :=
    congrArg (fun M : 𝕄 => M i j) (he z).2.2
  have hp : Pᵀ = P := by
    ext i j
    change selfLEProj ν (fun z => S z j i) t = selfLEProj ν (fun z => S z i j) t
    rw [show (fun z => S z j i) = fun z => S z i j from funext fun z => hs₀ z i j]
  have hq : Qᵀ = -Q := by
    ext i j
    change selfLEProj ν (fun z => N z j i) t = -selfLEProj ν (fun z => N z i j) t
    rw [show (fun z => N z j i) = fun z => -N z i j from funext fun z => hn₀ z i j]
    simp only [selfLEProj, mul_neg, integral_neg, neg_add]
  have ht : P.trace = 0 := by
    have hz : (fun z => (S z).trace) = fun _ => (0 : ℝ) := funext fun z => (he z).2.1
    unfold P
    rw [self_le_trace a ha hs, hz]
    simp [selfLEProj]
  refine ⟨hp, ht, hq, ?_, ?_, ?_⟩
  · rw [transpose_sub, hp, (he t).1]
  · rw [trace_sub, ht, (he t).2.1, sub_zero]
  · rw [transpose_sub, hq, (he t).2.2, neg_sub_neg, neg_sub]

end HarmonicMap
