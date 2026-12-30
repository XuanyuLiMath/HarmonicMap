module

public import HarmonicMap.SixSphere.SelfAWTwoAxis
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.Ring

/-!
# Combinations of the symmetric angular coordinates

III.4C.3, `main.tex` lines 14739–14776 and 14808–14818. The normalized
quadratic projection preserves the Frobenius norm of a linear combination,
including the centered even part used in (AW2).
-/

open Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The quadratic projection acts isometrically on combinations of trace-free symmetric matrices. -/
theorem self_aw_two_matrix (T T' : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    (hs' : T'ᵀ = T') (ht' : T'.trace = 0) (a b : ℝ) :
    let P := fun X : 𝕄 => harmonicProj 5 2 (fun η : 𝕋 =>
      Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin X η⟫)
    a • P T + b • P T' = P (a • T + b • T') ∧
      ‖a • P T + b • P T'‖ = ‖a • T + b • T'‖ := by
  intro P
  have h : a • P T + b • P T' = P (a • T + b • T') := by
    refine (harmonicProj_linear_combo (j := 2) a b (self_aw_two_isometry T hs ht).2.symm
      (self_aw_two_isometry T' hs' ht').2.symm).symm.trans ?_
    apply congrArg (harmonicProj 5 2)
    funext η
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      real_inner_smul_right]
    ring
  refine ⟨h, ?_⟩
  rw [h]
  have h₁ : (a • T + b • T')ᵀ = a • T + b • T' := by
    rw [transpose_add, transpose_smul, transpose_smul, hs, hs']
  have h₂ : (a • T + b • T').trace = 0 := by
    rw [trace_add, trace_smul, trace_smul, ht, ht', smul_zero, smul_zero, add_zero]
  exact (self_aw_two_isometry _ h₁ h₂).1

/-- Centering the even part commutes with the quadratic isometry. -/
theorem self_aw_two_center (T T' S₀ : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    (hs' : T'ᵀ = T') (ht' : T'.trace = 0) (hs₀ : S₀ᵀ = S₀) (ht₀ : S₀.trace = 0) :
    let P := fun X : 𝕄 => harmonicProj 5 2 (fun η : 𝕋 =>
      Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin X η⟫)
    ‖(1 / 2 : ℝ) • (P T + P T') - P S₀‖ = ‖(1 / 2 : ℝ) • (T + T') - S₀‖ := by
  intro P
  let U := (1 / 2 : ℝ) • (T + T')
  have h₁ : Uᵀ = U := by
    unfold U
    rw [transpose_smul, transpose_add, hs, hs']
  have h₂ : U.trace = 0 := by
    unfold U
    rw [trace_smul, trace_add, ht, ht', add_zero, smul_zero]
  have h : (1 / 2 : ℝ) • (P T + P T') = P U := by
    unfold U
    rw [smul_add, smul_add]
    exact (self_aw_two_matrix T T' hs ht hs' ht' (1 / 2) (1 / 2)).1
  rw [h]
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using
    (self_aw_two_matrix U S₀ h₁ h₂ hs₀ ht₀ 1 (-1)).2

end HarmonicMap
