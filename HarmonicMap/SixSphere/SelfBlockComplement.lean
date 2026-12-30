module

public import HarmonicMap.Defs.SelfBlock
import HarmonicMap.SixSphere.SelfBlockZero
import HarmonicMap.SixSphere.SelfChainLift
import HarmonicMap.SixSphere.SelfModeAdd
import HarmonicMap.SixSphere.SelfModeLine
import HarmonicMap.SixSphere.SelfModeLowerRow
import HarmonicMap.SixSphere.SelfModeRaisingColumn
import HarmonicMap.SixSphere.SelfModeReverse
import HarmonicMap.SixSphere.SelfModeTriangle
import HarmonicMap.SixSphere.SelfTransverseNext

/-!
# Mixed pairings with the tangential complement

III.2C.3, `main.tex` lines 11419–11440. Each of the three coordinates
of a transverse block pairs to zero with the tangential complement
in the adjacent degree, in either order.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- An input in the complement has zero pairing with every output block. -/
theorem self_block_complement_left {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ} {b : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 i) (hz : selfModeContract b = 0)
    (h₀ : selfModeAxis a b = 0) {y : Fin 3 → 𝓛} (hy : selfBlockValid a (i + 1) p y)
    (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a) b (selfBlockField a (i + 1) p y) = 0 := by
  obtain ⟨hm, hA, hN, _, hL⟩ := hy
  have hr : selfModeInteraction (w • a) (d • a) (e • a) b
      (selfChainRaise a (i + 1) p (y 0)) = 0 := by
    rcases le_or_gt p (i + 2) with hp | hp
    · exact self_mode_na i hb hz (self_chain_mem hp (hm 0)) _ _ _
    · rw [hA hp, self_chain_raise_zero, self_mode_zero_right]
  have ht : selfModeInteraction (w • a) (d • a) (e • a) b
      (selfChainTangent a (i + 1) p (y 1)) = 0 := by
    rcases le_or_gt p (i + 1) with hp | hp
    · rw [self_mode_line, self_transverse_next ha hb hz hp (hm 1), hz, h₀]
      simp only [inner_zero_left, inner_zero_right, mul_zero, add_zero]
    · rw [hN hp, self_chain_tangent_zero, self_mode_zero_right]
  have hl : selfModeInteraction (w • a) (d • a) (e • a) b
      (selfChainLower a (i + 1) p (y 2)) = 0 := by
    rcases lt_or_ge p (i + 1) with hp | hp
    · rw [selfChainLower, ite_eq_left hp]
      have h := self_mode_nl i hb hz (self_chain_mem (Nat.le_of_lt_succ hp) (hm 2)) a w d e
      rw [h₀, inner_zero_right, mul_zero] at h
      exact h
    · rw [hL hp, self_chain_lower_zero, self_mode_zero_right]
  rw [selfBlockField, self_mode_add_right, self_mode_add_right, hr, ht, hl, add_zero, add_zero]

/-- An output in the complement has zero pairing with every input block. -/
theorem self_block_complement_right {a : 𝔽} (_ha : ‖a‖ = 1) {i p : ℕ} {b : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 (i + 1)) (hz : selfModeContract b = 0)
    (h₀ : selfModeAxis a b = 0) {y : Fin 3 → 𝓛} (hy : selfBlockValid a i p y)
    (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a) (selfBlockField a i p y) b = 0 := by
  obtain ⟨hm, hA, hN, _, hL⟩ := hy
  have hr : selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainRaise a i p (y 0)) b = 0 := by
    rcases le_or_gt p (i + 1) with hp | hp
    · have h := self_mode_an i (self_chain_mem hp (hm 0)) hb hz a w d e
      rw [h₀, inner_zero_right, mul_zero] at h
      exact h
    · rw [hA hp, self_chain_raise_zero, self_mode_zero_left]
  have ht : selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainTangent a i p (y 1)) b = 0 := by
    rcases le_or_gt p i with hp | hp
    · exact self_mode_reverse hb hz h₀ hp (hm 1) w d e
    · rw [hN hp, self_chain_tangent_zero, self_mode_zero_left]
  have hl : selfModeInteraction (w • a) (d • a) (e • a)
      (selfChainLower a i p (y 2)) b = 0 := by
    rcases lt_or_ge p i with hp | hp
    · cases i with
      | zero => exact (Nat.not_lt_zero _ hp).elim
      | succ j =>
        rw [selfChainLower, ite_eq_left hp]
        exact self_mode_ln j (self_chain_mem (Nat.le_of_lt_succ hp) (hm 2)) hb hz _ _ _
    · rw [hL hp, self_chain_lower_zero, self_mode_zero_left]
  rw [selfBlockField, self_mode_add_left, self_mode_add_left, hr, ht, hl, add_zero, add_zero]

end HarmonicMap
