module

public import HarmonicMap.SixSphere.SelfXOIntegrable
public import HarmonicMap.SixSphere.SelfLEMat
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Matrix means of the varying source

III.6B.3 of `main.tex`. Projection onto radial constants preserves
the symmetric trace-free and skew-symmetric matrix spaces.
-/

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Each entry of the radial mean is the mean of that entry. -/
theorem self_lu_entry (a : 𝔼) (ha : ‖a‖ = 1) {S : ℝ → 𝕄}
    (hs : ContinuousOn S (Icc (-1) 1)) (i j : Fin 6) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, S t ∂ν) i j = ∫ t, S t i j ∂ν := by
  intro ν
  let entry : 𝕄 →ₗ[ℝ] ℝ :=
    { toFun := fun M => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (entry.toContinuousLinearMap.integral_comp_comm (self_xo_integrable a ha hs)).symm

/-- The two mean matrices satisfy the same symmetry and trace conditions. -/
theorem self_lu_mean (a : 𝔼) (ha : ‖a‖ = 1) {S N : ℝ → 𝕄}
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := ∫ t, S t ∂ν
    let Q := ∫ t, N t ∂ν
    Pᵀ = P ∧ P.trace = 0 ∧ Qᵀ = -Q := by
  intro ν P Q
  have hP (i j : Fin 6) : P i j = ∫ t, S t i j ∂ν := self_lu_entry a ha hs i j
  have hQ (i j : Fin 6) : Q i j = ∫ t, N t i j ∂ν := self_lu_entry a ha hn i j
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [transpose_apply, hP, hP]
    exact integral_congr_ae (ae_of_all _ fun t => congrArg (fun M : 𝕄 => M i j) (he t).1)
  · have hi (i : Fin 6) : Integrable (fun t => S t i i) ν :=
      self_pair_integrable a ha (self_le_mat_entry hs i i)
    simp only [Matrix.trace, diag_apply, hP]
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    change (∫ t, (S t).trace ∂ν) = 0
    simp_rw [fun t => (he t).2.1, integral_zero]
  · ext i j
    change Q j i = -(Q i j)
    rw [hQ, hQ, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun t => congrArg (fun M : 𝕄 => M i j) (he t).2.2)

end HarmonicMap
