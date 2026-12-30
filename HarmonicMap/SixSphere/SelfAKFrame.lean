module

public import HarmonicMap.Defs.SelfAKFrame
public import HarmonicMap.SixSphere.SelfAngularMatrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Coordinates of the first strong harmonic

III.5A.1 of `main.tex`. Decompose its unnormalized moment matrix by linear
maps so the same formulas hold for the radial derivative.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The normalized angular coefficients depend linearly and continuously on the matrix. -/
theorem self_ak_frame_maps :
    ∃ (A B : 𝕄 →L[ℝ] 𝕄) (C : 𝕄 →L[ℝ] ℝ),
      ⇑A = selfAKSym ∧ ⇑B = selfAKSkew ∧ ⇑C = selfAKTrace := by
  let c : 𝕄 →ₗ[ℝ] ℝ := (6 : ℝ)⁻¹ • traceLinearMap (Fin 6) ℝ ℝ
  let K : 𝕄 →ₗ[ℝ] 𝕄 := LinearMap.id - c.smulRight (1 : 𝕄)
  let J := (transposeLinearEquiv (Fin 6) (Fin 6) ℝ ℝ).toLinearMap.comp K
  let A := (2 * Real.sqrt 6)⁻¹ • (K + J)
  let B := (2 * Real.sqrt 6)⁻¹ • (K - J)
  have hc (M : 𝕄) : c M = M.trace / 6 := by
    change (6 : ℝ)⁻¹ * M.trace = _
    rw [div_eq_inv_mul]
  have hk (M : 𝕄) : K M = M - (M.trace / 6) • (1 : 𝕄) := by
    change M - c M • (1 : 𝕄) = _
    rw [hc]
  refine ⟨A.toContinuousLinearMap, B.toContinuousLinearMap, (-c).toContinuousLinearMap,
    funext fun M => ?_, funext fun M => ?_, funext fun M => ?_⟩
  · change (2 * Real.sqrt 6)⁻¹ • (K M + (K M)ᵀ) = _
    rw [hk]
    rfl
  · change (2 * Real.sqrt 6)⁻¹ • (K M - (K M)ᵀ) = _
    rw [hk]
    rfl
  · exact congrArg Neg.neg (hc M)

/-- Reconstruction of the matrix used in the two angular identities (5A.1). -/
theorem self_ak_frame (M : 𝕄) :
    (selfAKSym M)ᵀ = selfAKSym M ∧ (selfAKSym M).trace = 0 ∧
    (selfAKSkew M)ᵀ = -selfAKSkew M ∧
    M = Real.sqrt 6 • (selfAKSym M + selfAKSkew M - (selfAKTrace M / Real.sqrt 6) • (1 : 𝕄)) ∧
    ‖M‖ ^ 2 / 6 = selfAKTrace M ^ 2 + ‖selfAKSym M‖ ^ 2 + ‖selfAKSkew M‖ ^ 2 := by
  obtain ⟨hs, ht, hn, he, hq⟩ := self_angular_matrix M
  refine ⟨hs, ht, hn, ?_, ?_⟩
  · have h₆ : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
    conv_rhs =>
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ h₆, selfAKTrace, neg_smul, sub_neg_eq_add,
        add_comm]
    exact he
  · rw [selfAKTrace, neg_sq]
    exact hq

end HarmonicMap
