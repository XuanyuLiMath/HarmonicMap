module

public import HarmonicMap.SixSphere.SelfTransverseNext
public import HarmonicMap.SixSphere.SelfTransverseTangent
import HarmonicMap.SixSphere.SelfModeWeights
import HarmonicMap.SixSphere.SelfModeLine
import HarmonicMap.SixSphere.SelfChainInner
import Mathlib.Tactic.Ring

/-!
# Middle entry of the angular matrix

III.2C.3, `main.tex` lines 11400–11440. For a nonzero tangential
coordinate the remaining factor is c₀. The zero chain has no
tangential coordinate and distinct chains have zero interaction.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


private theorem middle_factor {p i : ℕ} (hp : p ≤ i) (hpos : 0 < p) :
    (selfTransverseN (i + 1) p)⁻¹ *
      (selfChainWeight i p * (1 - 1 / ((i : ℝ) + 4)) * selfTransverseN i p) =
        selfChainWeight i p * Real.sqrt (((i : ℝ) + 2) * (i + 3) / ((i + 1) * (i + 4))) := by
  have he : selfTransverseN (i + 1) p =
      Real.sqrt ((p : ℝ) * (p + 3) / (((i : ℝ) + 2) * (i + 4))) := by
    unfold selfTransverseN
    push_cast
    ring_nf
  have hf := self_mode_middle i p hp
  rw [mul_right_comm (selfChainWeight i p), ← mul_right_inj' (self_transverse_pos (i + 1) hpos).ne',
    mul_inv_cancel_left₀ (self_transverse_pos (i + 1) hpos).ne', he]
  exact hf.symm

/-- Nᵢ to Nᵢ₊₁. The missing p = 0 coordinate is set to zero. -/
theorem self_transverse_nn {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ}
    (hp : p ≤ i) (hr : r ≤ i + 1) {x y : 𝓛}
    (hx : x ∈ selfChainBase a p) (hy : y ∈ selfChainBase a r) (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a) (selfChainTangent a i p x)
      (selfChainTangent a (i + 1) r y) =
      selfChainWeight i p * Real.sqrt (((i : ℝ) + 2) * (i + 3) / ((i + 1) * (i + 4))) *
        w * (if p = r ∧ 0 < p then ⟪x, y⟫ else 0) := by
  have hz := self_transverse_tangent ha hp hx
  rw [self_mode_line, hz, self_transverse_tangent ha hr hy]
  simp only [inner_zero_left, mul_zero, add_zero]
  rw [self_transverse_next ha (self_transverse_tangent_mem hp hx) hz hr hy,
    self_transverse_axis_tangent ha hp hx, real_inner_smul_right, real_inner_comm]
  rcases eq_or_lt_of_le hr with he | he
  · subst r
    have hn : p ≠ i + 1 := by omega
    simp only [self_chain_boundary, hn, false_and, ite_false, zero_mul, mul_zero]
  rw [self_chain_inner ha hp (Nat.le_of_lt_succ he) hx hy]
  by_cases heq : p = r
  · subst r
    simp only [ite_true, true_and]
    rcases Nat.eq_zero_or_pos p with h | h
    · subst p
      simp [selfTransverseN]
    · rw [ite_eq_left h, ← mul_assoc _ (selfTransverseN i p) ⟪x, y⟫,
        ← mul_assoc (selfTransverseN (i + 1) p)⁻¹ _ ⟪x, y⟫, middle_factor hp h]
      ring
  · simp only [heq, ite_false, false_and, mul_zero]

end HarmonicMap
