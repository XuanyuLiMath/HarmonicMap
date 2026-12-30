module

public import HarmonicMap.Defs.SelfChain
import HarmonicMap.SixSphere.SelfChainLift
import HarmonicMap.SixSphere.SelfChainSplit
import HarmonicMap.SixSphere.SelfChainWeight

/-!
# Spanning a harmonic degree by angular chains

III.2C.3, `main.tex` lines 11380–11402. At each degree, split off a
primitive and absorb the upward weights into the earlier primitives.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Each harmonic is a finite sum of lifts from the primitive spaces. -/
theorem self_chain_span (a : 𝔽) (i : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 i) :
    ∃ x : ℕ → 𝓛, (∀ p, x p ∈ selfChainBase a p) ∧
      φ = ∑ p ∈ Finset.range (i + 1), selfChainLift a p i (x p) := by
  induction i generalizing φ with
  | zero =>
    refine ⟨fun p => if p = 0 then φ else 0, ?_, ?_⟩
    · intro p
      dsimp only
      split
      · subst p
        exact hφ
      · exact Submodule.zero_mem _
    · simp [self_chain_start]
  | succ i ih =>
    obtain ⟨ψ, hψ, z, hz, hz₀, he⟩ := self_chain_split a i hφ
    obtain ⟨x, hx, hxψ⟩ := ih hψ
    refine ⟨fun p => if p ≤ i then selfChainWeight i p • x p else
      if p = i + 1 then z else 0, ?_, ?_⟩
    · intro p
      dsimp only
      split
      · exact Submodule.smul_mem _ _ (hx p)
      · split
        · subst p
          rw [selfChainBase]
          exact ⟨hz, hz₀⟩
        · exact Submodule.zero_mem _
    · dsimp only
      rw [Finset.sum_range_succ, self_chain_start, ite_eq_right (Nat.not_succ_le_self i),
        ite_eq_left rfl, he, hxψ, map_sum]
      apply congrArg (· + z)
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpi := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
      rw [ite_eq_left hpi, self_chain_lift a hpi, map_smul, map_smul,
        inv_smul_smul₀ (self_chain_pos hpi).ne']

end HarmonicMap
