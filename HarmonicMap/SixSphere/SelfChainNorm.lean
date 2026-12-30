module

public import HarmonicMap.SixSphere.SelfChainInner
import HarmonicMap.SixSphere.SelfChainSpan

/-!
# Norm of the raising step along a fixed direction

III.2C.3, `main.tex` lines 11428–11440. Orthogonality of the transverse
chains reduces the norm bound to the largest scalar chain coefficient.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem chain_parseval_finset {a : 𝔽} (ha : ‖a‖ = 1) (i : ℕ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p ≤ i) {x : ℕ → 𝓛} (hx : ∀ p, x p ∈ selfChainBase a p) :
    ‖∑ p ∈ s, selfChainLift a p i (x p)‖ ^ 2 = ∑ p ∈ s, ‖x p‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun p hp => ?_
  rw [inner_sum, sum_eq_single_of_mem p hp, self_chain_inner ha (hs p hp) (hs p hp) (hx p) (hx p),
    ite_eq_left rfl, real_inner_self_eq_norm_sq]
  intro r hr hrp
  rw [self_chain_inner ha (hs p hp) (hs r hr) (hx p) (hx r), ite_eq_right hrp.symm]

/-- The mass of a degree is the sum of the masses of its primitive coefficients. -/
theorem self_chain_parseval {a : 𝔽} (ha : ‖a‖ = 1) (i : ℕ) {x : ℕ → 𝓛}
    (hx : ∀ p, x p ∈ selfChainBase a p) :
    ‖∑ p ∈ range (i + 1), selfChainLift a p i (x p)‖ ^ 2 =
      ∑ p ∈ range (i + 1), ‖x p‖ ^ 2 :=
  chain_parseval_finset ha i (fun _ hp => Nat.le_of_lt_succ (mem_range.mp hp)) hx

/-- Raising an arbitrary scalar harmonic has norm at most the weight of the degree-zero chain. -/
theorem self_chain_norm {a : 𝔽} (ha : ‖a‖ = 1) (i : ℕ) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) :
    ‖dirStep 5 (i + 1) a φ‖ ≤ selfChainWeight i 0 * ‖φ‖ := by
  obtain ⟨x, hx, he⟩ := self_chain_span a i hφ
  let y := fun p => selfChainWeight i p • x p
  have hy (p) : y p ∈ selfChainBase a p := Submodule.smul_mem _ _ (hx p)
  have hu : dirStep 5 (i + 1) a φ = ∑ p ∈ range (i + 1), selfChainLift a p (i + 1) (y p) := by
    rw [he, map_sum]
    refine sum_congr rfl fun p hp => ?_
    unfold y
    rw [map_smul, self_chain_up a (Nat.le_of_lt_succ (mem_range.mp hp))]
  have hs : ∀ p ∈ range (i + 1), p ≤ i + 1 := fun _ hp => (mem_range.mp hp).le
  have hw := (self_chain_pos (Nat.zero_le i)).le
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hw (norm_nonneg φ))).mp
  rw [hu, chain_parseval_finset ha (i + 1) hs hy, mul_pow, he, self_chain_parseval ha i hx,
    mul_sum]
  refine sum_le_sum fun p hp => ?_
  unfold y
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hp' := (self_chain_pos (Nat.le_of_lt_succ (mem_range.mp hp))).le
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hp' hw).mpr (self_chain_max i p)) (sq_nonneg _)

end HarmonicMap
