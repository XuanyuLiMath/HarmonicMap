module

public import HarmonicMap.SixSphere.SelfBlockSum
public import HarmonicMap.SixSphere.SelfBlockExpansion
public import HarmonicMap.SixSphere.SelfBlockLift
import HarmonicMap.SixSphere.SelfBlockEstimate
import HarmonicMap.SixSphere.SelfModeComplementBound
import HarmonicMap.SixSphere.SelfChainWeight
import Mathlib.Tactic.Positivity

/-!
# Operator norm reduction for (TM)

III.2C.3, `main.tex` lines 11380–11442. For a fixed unit direction,
a bound on the real matrices with their absent rows and columns removed
and on the scalar complement bounds the entire adjacent interaction.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


private theorem block_outside {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ}
    {x y : Fin 3 → 𝓛} (hx : selfBlockValid a i p x) (hy : selfBlockValid a (i + 1) p y)
    (w d e : ℝ) (hp : i + 1 < p) :
    selfBlockForm i p w d e x y = 0 := by
  have h := self_block_pair ha hx hy w d e
  rw [ite_eq_left rfl, self_block_absent a i p hx hp, self_mode_zero_left] at h
  exact h.symm

/-- The norm bound for the angular form follows from the real three-by-three
matrices of (TM) and the bound on the orthogonal complement. -/
theorem self_block_bound {a : 𝔽} (ha : ‖a‖ = 1) {i : ℕ} (w d e : ℝ)
    {C : ℝ} (hq : selfChainWeight i 0 * |w| ≤ C)
    (hM : ∀ p ≤ i + 1, ∀ x y : Fin 3 → ℝ,
      (i < p → x 1 = 0) → (p = 0 → x 1 = 0) → (i ≤ p → x 2 = 0) →
      (p = 0 → y 1 = 0) → (i + 1 ≤ p → y 2 = 0) →
      |selfBlockForm i p w d e x y| ≤ C * Real.sqrt (selfBlockMass x) *
        Real.sqrt (selfBlockMass y))
    {b c : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hc : ∀ k, c k ∈ sphericalHarmonic 5 (i + 1)) :
    |selfModeInteraction (w • a) (d • a) (e • a) b c| ≤
      C * Real.sqrt (∑ k, ‖b k‖ ^ 2) * Real.sqrt (∑ k, ‖c k‖ ^ 2) := by
  have hC := (mul_nonneg (self_chain_pos (Nat.zero_le i)).le (abs_nonneg w)).trans hq
  obtain ⟨u, B, hu, hB, hBz, hBa, he, hm⟩ := self_block_expansion ha
    (n := i + 3) (by omega) hb
  obtain ⟨v, D, hv, hD, hDz, hDa, he', hm'⟩ := self_block_expansion ha
    (n := i + 3) (by omega) hc
  rw [hm, hm', he, he', self_block_sum ha _ hu hv hB hBz hBa hD hDz hDa]
  refine self_block_estimate _ hC (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (fun _ _ => self_block_mass_nonneg _)
    (fun _ _ => self_block_mass_nonneg _) ?_ ?_
  · intro p _
    rcases le_or_gt p (i + 1) with hp | hp
    · refine self_block_lift i p w d e hC (u p) (v p) fun x y hx hy => ?_
      exact hM p hp x y (fun h => hx 1 ((hu p).2.2.1 h))
        (fun h => hx 1 ((hu p).2.2.2.1 h)) (fun h => hx 2 ((hu p).2.2.2.2 h))
        (fun h => hy 1 ((hv p).2.2.2.1 h)) (fun h => hy 2 ((hv p).2.2.2.2 h))
    · rw [block_outside ha (hu p) (hv p) w d e hp, abs_zero]
      positivity
  · exact (self_mode_complement_bound ha hB hD hBz hDz w d e).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _))

end HarmonicMap
