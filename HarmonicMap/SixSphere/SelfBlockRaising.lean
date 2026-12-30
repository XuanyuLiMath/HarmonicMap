module

public import HarmonicMap.SixSphere.SelfBlockZero
public import HarmonicMap.SixSphere.SelfModeAdd
import HarmonicMap.SixSphere.SelfTransverseRaising

/-!
# The raising column in the common range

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

/-- The A to A entry, extended by zero. -/
theorem self_block_aa :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainRaise a i p (x 0)) (selfChainRaise a (i + 1) r (y 0)) =
    selfModeU i * selfTransverseA (i + 1) r * (w + d) * (if p = r then ⟪x 0, y 0⟫ else 0) := by
  by_cases hp : p ≤ i + 1
  · by_cases hr : r ≤ i + 2
    · exact self_transverse_aa ha hp hr (hx.1 0) (hy.1 0) w d e
    · simp only [hy.2.1 (by omega), self_chain_raise_zero, self_mode_zero_right,
        inner_zero_right, ite_self, mul_zero]
  · simp only [hx.2.1 (by omega), self_chain_raise_zero, self_mode_zero_left,
      inner_zero_left, ite_self, mul_zero]

/-- The A to N entry, extended by zero. -/
theorem self_block_an :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainRaise a i p (x 0)) (selfChainTangent a (i + 1) r (y 1)) =
    -(selfModeU i * selfTransverseN (i + 1) r) / ((i : ℝ) + 1) *
      (w - (i + 1) * d) * (if p = r then ⟪x 0, y 1⟫ else 0) := by
  by_cases hp : p ≤ i + 1
  · by_cases hr : r ≤ i + 1
    · exact self_transverse_an ha hp hr (hx.1 0) (hy.1 1) w d e
    · simp only [hy.2.2.1 (by omega), self_chain_tangent_zero, self_mode_zero_right,
        inner_zero_right, ite_self, mul_zero]
  · simp only [hx.2.1 (by omega), self_chain_raise_zero, self_mode_zero_left,
      inner_zero_left, ite_self, mul_zero]

/-- The A to L entry, extended by zero. -/
theorem self_block_al :
    selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainRaise a i p (x 0)) (selfChainLower a (i + 1) r (y 2)) =
    2 * selfModeU i * selfTransverseL (i + 1) r / (((i : ℝ) + 1) * (i + 2)) *
      (w + ((i : ℝ) + 1) * (i + 2) / 2 * d + ((i : ℝ) + 3) * (i + 4) / 2 * e) *
      (if p = r then ⟪x 0, y 2⟫ else 0) := by
  by_cases hp : p ≤ i + 1
  · by_cases hr : r ≤ i + 1
    · exact self_transverse_al ha hp hr (hx.1 0) (hy.1 2) w d e
    · simp only [hy.2.2.2.2 (by omega), self_chain_lower_zero, self_mode_zero_right,
        inner_zero_right, ite_self, mul_zero]
  · simp only [hx.2.1 (by omega), self_chain_raise_zero, self_mode_zero_left,
      inner_zero_left, ite_self, mul_zero]

end HarmonicMap
