module

public import HarmonicMap.SixSphere.SelfBlockZero
public import HarmonicMap.SixSphere.SelfModeAdd
import HarmonicMap.SixSphere.SelfTransverseMiddle
import HarmonicMap.SixSphere.SelfTransverseLower

/-!
# The lower entries in the common range

III.2C.3, `main.tex` lines 11380–11440. The coefficients vanish
against any missing coordinate because that coordinate is zero.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


variable {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ} {x y : Fin 3 → 𝓛}
    (hx : selfBlockValid a i p x) (hy : selfBlockValid a (i + 1) r y) (w d e : ℝ)

include ha hx hy

/-- The N to N entry, extended by zero. -/
theorem self_block_nn :
    selfModeInteraction (w • a) (d • a) (e • a) (selfChainTangent a i p (x 1))
      (selfChainTangent a (i + 1) r (y 1)) =
      selfChainWeight i p * Real.sqrt (((i : ℝ) + 2) * (i + 3) / ((i + 1) * (i + 4))) *
        w * (if p = r then ⟪x 1, y 1⟫ else 0) := by
  by_cases hp : p ≤ i
  · by_cases hr : r ≤ i + 1
    · have h := self_transverse_nn ha hp hr (hx.1 1) (hy.1 1) w d e
      rcases Nat.eq_zero_or_pos p with h₀ | h₀
      · simp only [hx.2.2.2.1 h₀, self_chain_tangent_zero, self_mode_zero_left, inner_zero_left,
          ite_self, mul_zero]
      · simpa only [h₀, and_true] using h
    · simp only [hy.2.2.1 (by omega), self_chain_tangent_zero, self_mode_zero_right,
        inner_zero_right, ite_self, mul_zero]
  · simp only [hx.2.2.1 (by omega), self_chain_tangent_zero, self_mode_zero_left,
      inner_zero_left, ite_self, mul_zero]

/-- The N to L entry, extended by zero. -/
theorem self_block_nl :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainTangent a i p (x 1)) (selfChainLower a (i + 1) r (y 2)) =
    selfModeV (i + 1) * selfTransverseN i p / ((i : ℝ) + 4) *
      (w + (i + 4) * e) * (if p = r then ⟪x 1, y 2⟫ else 0) := by
  by_cases hp : p ≤ i
  · by_cases hr : r ≤ i + 1
    · exact self_transverse_nl ha hp hr (hx.1 1) (hy.1 2) w d e
    · simp only [hy.2.2.2.2 (by omega), self_chain_lower_zero, self_mode_zero_right,
        inner_zero_right, ite_self, mul_zero]
  · simp only [hx.2.2.1 (by omega), self_chain_tangent_zero, self_mode_zero_left,
      inner_zero_left, ite_self, mul_zero]

/-- The L to L entry, extended by zero. -/
theorem self_block_ll :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainLower a i p (x 2)) (selfChainLower a (i + 1) r (y 2)) =
    selfModeV (i + 1) * selfTransverseL i p * (w + e) * (if p = r then ⟪x 2, y 2⟫ else 0) := by
  by_cases hp : p ≤ i
  · by_cases hr : r ≤ i + 1
    · exact self_transverse_ll ha hp hr (hx.1 2) (hy.1 2) w d e
    · simp only [hy.2.2.2.2 (by omega), self_chain_lower_zero, self_mode_zero_right,
        inner_zero_right, ite_self, mul_zero]
  · simp only [hx.2.2.2.2 (by omega), self_chain_lower_zero, self_mode_zero_left,
      inner_zero_left, ite_self, mul_zero]

end HarmonicMap
