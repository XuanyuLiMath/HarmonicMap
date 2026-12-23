module

public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Defs.ConformalField
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The degree-`0` extension of a linear map
-/

open Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d : ℕ}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- The degree-`0` extension of a linear map is smooth off the origin. -/
theorem contDiffOn_homExt_clm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : (𝔼 d) →L[ℝ] F) : ContDiffOn ℝ ∞ (homExt fun ζ => M ζ) {0}ᶜ :=
  contDiffOn_homExt_of_contDiffOn M.contDiff.contDiffOn

/-- The derivative of the degree-`0` extension of a linear map. -/
theorem conformalField_clm {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : (𝔼 d) →L[ℝ] F) (v : 𝔼 d) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    conformalField (fun ζ => M ζ) v ξ = M v - ⟪ξ, v⟫ • M ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hn : HasFDerivAt (fun x : 𝔼 d => ‖x‖) (innerSL ℝ ξ) ξ := by
    have h := (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.sqrt (by simp [hξn])
    simp only [Real.sqrt_sq (norm_nonneg _), hξn, one_pow, Real.sqrt_one, mul_one] at h
    convert h using 1
    ext w; simp
  have h1 : HasFDerivAt (homExt fun ζ => M ζ)
      (M ∘L (‖ξ‖⁻¹ • ContinuousLinearMap.id ℝ (𝔼 d)
        + ((-(‖ξ‖ ^ 2)⁻¹) • innerSL ℝ ξ).smulRight ξ)) ξ :=
    M.hasFDerivAt.comp ξ (((hasDerivAt_inv (by simp [hξn])).comp_hasFDerivAt ξ hn).fun_smul
      (hasFDerivAt_id ξ))
  rw [conformalField, h1.fderiv]
  simp [hξn, sub_eq_add_neg]

end HarmonicMap
