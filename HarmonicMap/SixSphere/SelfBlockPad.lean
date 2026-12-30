module

public import HarmonicMap.SixSphere.SelfBlockZero
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# A common finite range for transverse blocks

III.2C.3, `main.tex` lines 11380–11440. Pad each of the three
coordinate families by zero past its last degree. This preserves
both the vector field and the sum of the squared primitive norms.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem pad_sum {V : Type*} [AddCommMonoid V] {m n : ℕ} (hm : m ≤ n)
    (x : ℕ → 𝓛) (f : ℕ → 𝓛 → V) (hf : ∀ p, f p 0 = 0) :
    (∑ p ∈ range m, f p (x p)) = ∑ p ∈ range n, f p (if p < m then x p else 0) := by
  refine sum_subset_zero_on_sdiff (range_mono hm) ?_ ?_
  · intro p hp
    rw [ite_eq_right (mt mem_range.mpr (mem_sdiff.mp hp).2), hf]
  · intro p hp
    rw [ite_eq_left (mem_range.mp hp)]

private theorem pad_norm {m n : ℕ} (hm : m ≤ n) (x : ℕ → 𝓛) :
    (∑ p ∈ range m, ‖x p‖ ^ 2) = ∑ p ∈ range n, ‖if p < m then x p else 0‖ ^ 2 :=
  pad_sum hm x (fun _ v => ‖v‖ ^ 2) (by simp)

/-- Pad all coordinates and retain the masses of both outer columns separately. -/
theorem self_block_pad_outer {a : 𝔽} {i n : ℕ} (hn : i + 2 ≤ n) {x y z : ℕ → 𝓛}
    (hx : ∀ p, x p ∈ selfChainBase a p) (hy : ∀ p, y p ∈ selfChainBase a p)
    (hy₀ : y 0 = 0) (hz : ∀ p, z p ∈ selfChainBase a p) :
    ∃ u : ℕ → Fin 3 → 𝓛, (∀ p, selfBlockValid a i p (u p)) ∧
      ((∑ p ∈ range (i + 2), selfChainRaise a i p (x p)) +
        (∑ p ∈ range (i + 1), selfChainTangent a i p (y p)) +
        (∑ p ∈ range i, selfChainLower a i p (z p)) =
        ∑ p ∈ range n, selfBlockField a i p (u p)) ∧
      (∑ p ∈ range (i + 2), ‖x p‖ ^ 2) + (∑ p ∈ range (i + 1), ‖y p‖ ^ 2) +
        (∑ p ∈ range i, ‖z p‖ ^ 2) = (∑ p ∈ range n, selfBlockMass (u p)) ∧
      (∑ p ∈ range i, ‖z p‖ ^ 2) = ∑ p ∈ range n, ‖u p 2‖ ^ 2 ∧
      (∑ p ∈ range (i + 2), ‖x p‖ ^ 2) = ∑ p ∈ range n, ‖u p 0‖ ^ 2 := by
  let u : ℕ → Fin 3 → 𝓛 := fun p =>
    ![if p < i + 2 then x p else 0, if p < i + 1 then y p else 0, if p < i then z p else 0]
  have h₁ : i + 1 ≤ n := by omega
  have h₀ : i ≤ n := by omega
  refine ⟨u, ?_, ?_, ?_, pad_norm h₀ z, pad_norm hn x⟩
  · intro p
    have hmem (m : ℕ) (v : 𝓛) (hv : v ∈ selfChainBase a p) :
        (if p < m then v else 0) ∈ selfChainBase a p := by
      split
      · exact hv
      · exact Submodule.zero_mem _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact hmem (i + 2) _ (hx p)
      · exact hmem (i + 1) _ (hy p)
      · exact hmem i _ (hz p)
    · intro hp
      change (if p < i + 2 then x p else 0) = 0
      rw [ite_eq_right (by omega : ¬p < i + 2)]
    · intro hp
      change (if p < i + 1 then y p else 0) = 0
      rw [ite_eq_right (by omega : ¬p < i + 1)]
    · rintro rfl
      simp [u, hy₀]
    · intro hp
      change (if p < i then z p else 0) = 0
      rw [ite_eq_right (not_lt.mpr hp)]
  · simp only [selfBlockField, sum_add_distrib]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
      (pad_sum hn x (selfChainRaise a i) (self_chain_raise_zero a i))
      (pad_sum h₁ y (selfChainTangent a i) (self_chain_tangent_zero a i)))
      (pad_sum h₀ z (selfChainLower a i) (self_chain_lower_zero a i))
  · simp only [selfBlockMass, sum_add_distrib]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (pad_norm hn x) (pad_norm h₁ y)) (pad_norm h₀ z)

/-- Pad all coordinates and retain the mass of the lowering column separately. -/
theorem self_block_pad_lower {a : 𝔽} {i n : ℕ} (hn : i + 2 ≤ n) {x y z : ℕ → 𝓛}
    (hx : ∀ p, x p ∈ selfChainBase a p) (hy : ∀ p, y p ∈ selfChainBase a p)
    (hy₀ : y 0 = 0) (hz : ∀ p, z p ∈ selfChainBase a p) :
    ∃ u : ℕ → Fin 3 → 𝓛, (∀ p, selfBlockValid a i p (u p)) ∧
      ((∑ p ∈ range (i + 2), selfChainRaise a i p (x p)) +
        (∑ p ∈ range (i + 1), selfChainTangent a i p (y p)) +
        (∑ p ∈ range i, selfChainLower a i p (z p)) =
        ∑ p ∈ range n, selfBlockField a i p (u p)) ∧
      (∑ p ∈ range (i + 2), ‖x p‖ ^ 2) + (∑ p ∈ range (i + 1), ‖y p‖ ^ 2) +
        (∑ p ∈ range i, ‖z p‖ ^ 2) = (∑ p ∈ range n, selfBlockMass (u p)) ∧
      (∑ p ∈ range i, ‖z p‖ ^ 2) = ∑ p ∈ range n, ‖u p 2‖ ^ 2 := by
  obtain ⟨u, hu, hf, hm, hl, -⟩ := self_block_pad_outer hn hx hy hy₀ hz
  exact ⟨u, hu, hf, hm, hl⟩

/-- Place the three primitive coordinates in valid blocks over any common larger range. -/
theorem self_block_pad {a : 𝔽} {i n : ℕ} (hn : i + 2 ≤ n) {x y z : ℕ → 𝓛}
    (hx : ∀ p, x p ∈ selfChainBase a p) (hy : ∀ p, y p ∈ selfChainBase a p)
    (hy₀ : y 0 = 0) (hz : ∀ p, z p ∈ selfChainBase a p) :
    ∃ u : ℕ → Fin 3 → 𝓛, (∀ p, selfBlockValid a i p (u p)) ∧
      ((∑ p ∈ range (i + 2), selfChainRaise a i p (x p)) +
        (∑ p ∈ range (i + 1), selfChainTangent a i p (y p)) +
        (∑ p ∈ range i, selfChainLower a i p (z p)) =
        ∑ p ∈ range n, selfBlockField a i p (u p)) ∧
      (∑ p ∈ range (i + 2), ‖x p‖ ^ 2) + (∑ p ∈ range (i + 1), ‖y p‖ ^ 2) +
        (∑ p ∈ range i, ‖z p‖ ^ 2) = ∑ p ∈ range n, selfBlockMass (u p) := by
  obtain ⟨u, hu, hf, hm, -⟩ := self_block_pad_lower hn hx hy hy₀ hz
  exact ⟨u, hu, hf, hm⟩

end HarmonicMap
