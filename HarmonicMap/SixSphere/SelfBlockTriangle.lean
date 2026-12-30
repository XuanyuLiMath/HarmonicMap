module

public import HarmonicMap.SixSphere.SelfBlockZero
public import HarmonicMap.SixSphere.SelfModeAdd
import HarmonicMap.SixSphere.SelfTransverseTangent
import HarmonicMap.SixSphere.SelfModeTriangle
import HarmonicMap.SixSphere.SelfChainLift

/-!
# Strictly upper triangular zeros for the padded coordinates

III.2C.3, `main.tex` lines 11380–11440. These zeros hold for three
arbitrary vector coefficients, independently of the transverse degrees.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


variable {a : 𝔽} {i p r : ℕ} {x y : Fin 3 → 𝓛}
    (hx : selfBlockValid a i p x) (hy : selfBlockValid a (i + 1) r y)

include hx hy

/-- A tangential input has zero interaction with a raising output. -/
theorem self_block_na (ha : ‖a‖ = 1) (w d e : 𝔽) :
    selfModeInteraction w d e (selfChainTangent a i p (x 1))
      (selfChainRaise a (i + 1) r (y 0)) = 0 := by
  by_cases hp : p ≤ i
  · by_cases hr : r ≤ i + 2
    · exact self_mode_na i (self_transverse_tangent_mem hp (hx.1 1))
        (self_transverse_tangent ha hp (hx.1 1)) (self_chain_mem hr (hy.1 0)) w d e
    · rw [hy.2.1 (by omega), self_chain_raise_zero, self_mode_zero_right]
  · rw [hx.2.2.1 (by omega), self_chain_tangent_zero, self_mode_zero_left]

/-- A lowering input has zero interaction with a raising output. -/
theorem self_block_la (w d e : 𝔽) :
    selfModeInteraction w d e (selfChainLower a i p (x 2))
      (selfChainRaise a (i + 1) r (y 0)) = 0 := by
  by_cases hp : p < i
  · by_cases hr : r ≤ i + 2
    · cases i with
      | zero => exact (Nat.not_lt_zero _ hp).elim
      | succ j =>
        rw [selfChainLower, ite_eq_left hp]
        exact self_mode_la j (self_chain_mem (Nat.le_of_lt_succ hp) (hx.1 2))
          (self_chain_mem hr (hy.1 0)) w d e
    · rw [hy.2.1 (by omega), self_chain_raise_zero, self_mode_zero_right]
  · rw [selfChainLower, ite_eq_right hp, self_mode_zero_left]

/-- A lowering input has zero interaction with a tangential output. -/
theorem self_block_ln (ha : ‖a‖ = 1) (w d e : 𝔽) :
    selfModeInteraction w d e (selfChainLower a i p (x 2))
      (selfChainTangent a (i + 1) r (y 1)) = 0 := by
  by_cases hp : p < i
  · by_cases hr : r ≤ i + 1
    · cases i with
      | zero => exact (Nat.not_lt_zero _ hp).elim
      | succ j =>
        rw [selfChainLower, ite_eq_left hp]
        exact self_mode_ln j (self_chain_mem (Nat.le_of_lt_succ hp) (hx.1 2))
          (self_transverse_tangent_mem hr (hy.1 1))
          (self_transverse_tangent ha hr (hy.1 1)) w d e
    · rw [hy.2.2.1 (by omega), self_chain_tangent_zero, self_mode_zero_right]
  · rw [selfChainLower, ite_eq_right hp, self_mode_zero_left]

end HarmonicMap
