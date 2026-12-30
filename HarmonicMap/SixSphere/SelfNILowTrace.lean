module

public import HarmonicMap.Defs.SelfNHProfiles
public import HarmonicMap.Defs.SelfMS
import Mathlib.Tactic.Ring

/-!
# Trace contribution of the low mean in (7B.5)

III.7B.5 of `main.tex`. Combine the height factor with the weighted
derivative before expanding the three signed radius polynomials.
-/

open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The trace row of the low mean, including the retained fraction from (6B.6). -/
theorem self_ni_low_trace (b v : 𝔽) (t : ℝ) (ht : 0 ≤ 1 - t ^ 2) :
    let r := Real.sqrt (1 - t ^ 2)
    selfMSLow b v (selfLCMean b v t) ((21 / 4 * t * (1 - t ^ 2)) • b) t (1, 0, 0) =
      0.84 * (selfNHHBB r * ‖b‖ ^ 2 + selfNHHBV r * ⟪b, v⟫ + selfNHHVV r * ‖v‖ ^ 2) := by
  have h (c d : ℝ) : 2 * t * (c * (21 / 4 * t * (1 - t ^ 2) * d)) =
      21 / 2 * t ^ 2 * (1 - t ^ 2) * (c * d) := by ring
  have ht₂ : t ^ 2 = 1 - Real.sqrt (1 - t ^ 2) ^ 2 := by
    rw [Real.sq_sqrt ht, sub_sub_cancel]
  simp only [selfMSLow, selfLAZeroHigh, selfLAZeroRow, map_zero, LinearMap.zero_apply,
    inner_zero_right, add_zero, zero_div, smul_zero, zero_add, real_inner_smul_right, h]
  simp only [selfLCMean, selfLAU, selfLAUB, selfLAUV, selfLAM, selfOCFiveMB, selfOCFiveMV,
    selfLAGDual, selfPairDOne, selfPairP, selfPairD, inner_add_left, inner_sub_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm v b, selfNHHBB, selfNHHBV, selfNHHVV]
  generalize Real.sqrt (1 - t ^ 2) = r at ht₂ ⊢
  rw [ht₂]
  ring

end HarmonicMap
