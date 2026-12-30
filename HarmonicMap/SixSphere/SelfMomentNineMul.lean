module

public import HarmonicMap.SixSphere.SelfMomentNineHalf
import Mathlib.Tactic.Ring

/-!
# The scalar multiplier in the adjacent-degree estimate

III.3E.5, `main.tex` lines 13373–13394. Scale the unit coordinate
bound by the length of the direction in (M.9). The zero direction
also has a decomposition as its norm times a unit vector.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The adjacent-degree scalar estimate for an arbitrary multiplier direction. -/
theorem self_moment_nine_mul (a : 𝔼) {i j : ℕ} (hij : i + 1 = j ∨ j + 1 = i)
    {U V : 𝓛} (hU : U ∈ sphericalHarmonic 6 i) (hV : V ∈ sphericalHarmonic 6 j) :
    |⟪sphereMul 6 a U, V⟫| ≤ ‖a‖ / 2 * ‖U‖ * ‖V‖ := by
  obtain ⟨b, hb, he⟩ : ∃ b : 𝔼, ‖b‖ = 1 ∧ ‖a‖ • b = a := by
    by_cases ha : a = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [ha]⟩
    · exact ⟨‖a‖⁻¹ • a, norm_smul_inv_norm ha, smul_inv_smul₀ (norm_ne_zero_iff.mpr ha) a⟩
  conv_lhs =>
    rw [← he, sphereMul_smul, real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg a)]
  have h := self_moment_nine_half hb hij hU hV
  refine (mul_le_mul_of_nonneg_left h (norm_nonneg a)).trans_eq ?_
  ring

end HarmonicMap
