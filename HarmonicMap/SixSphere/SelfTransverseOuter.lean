module

public import HarmonicMap.Defs.SelfTransverse
import HarmonicMap.SixSphere.SelfChainSpan
import HarmonicMap.SixSphere.SelfChainNorm

/-!
# Chain expansions of the raising and lowering spaces

III.2C.3, `main.tex` lines 11380–11440. Embed the scalar expansion
at each neighboring degree and retain its Parseval identity. At vector
degree zero the lowering sum is empty.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem mode_embed_sum (i : ℕ) (r : ℝ) (s : Finset ℕ) (f : ℕ → 𝓛) :
    selfModeEmbed i r (∑ p ∈ s, f p) = ∑ p ∈ s, selfModeEmbed i r (f p) := by
  funext k
  refine Eq.trans ?_ (Finset.sum_apply k s (fun p => selfModeEmbed i r (f p))).symm
  simp only [selfModeEmbed, map_sum, smul_sum]

/-- The raising expansion includes the primitive at degree `i + 1`. -/
theorem self_transverse_raise_span {a : 𝔽} (ha : ‖a‖ = 1) {i : ℕ} {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) :
    ∃ x : ℕ → 𝓛, (∀ p, x p ∈ selfChainBase a p) ∧
      selfModeEmbed i (selfModeU i) φ = ∑ p ∈ range (i + 2), selfChainRaise a i p (x p) ∧
      ‖φ‖ ^ 2 = ∑ p ∈ range (i + 2), ‖x p‖ ^ 2 := by
  obtain ⟨x, hx, he⟩ := self_chain_span a (i + 1) hφ
  refine ⟨x, hx, ?_, ?_⟩
  · rw [he]
    exact mode_embed_sum i (selfModeU i) (range (i + 2)) (fun p => selfChainLift a p (i + 1) (x p))
  · rw [he]
    exact self_chain_parseval ha (i + 1) hx

/-- The lowering expansion only uses starting degrees strictly below the vector degree. -/
theorem self_transverse_lower_span {a : 𝔽} (ha : ‖a‖ = 1) {i : ℕ} {ψ : 𝓛}
    (hψ : ψ ∈ sphericalHarmonic 5 (i - 1)) (h₀ : i = 0 → ψ = 0) :
    ∃ z : ℕ → 𝓛, (∀ p, z p ∈ selfChainBase a p) ∧
      selfModeEmbed i (selfModeV i) ψ = ∑ p ∈ range i, selfChainLower a i p (z p) ∧
      ‖ψ‖ ^ 2 = ∑ p ∈ range i, ‖z p‖ ^ 2 := by
  cases i with
  | zero =>
    refine ⟨fun _ => 0, fun _ => Submodule.zero_mem _, ?_, ?_⟩
    · rw [h₀ rfl, range_zero, sum_empty]
      funext k
      simp [selfModeEmbed]
    · simp [h₀ rfl]
  | succ i =>
    obtain ⟨z, hz, he⟩ := self_chain_span a i hψ
    refine ⟨z, hz, ?_, ?_⟩
    · rw [he, mode_embed_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [selfChainLower, ite_eq_left (mem_range.mp hp), Nat.succ_sub_one]
    · rw [he]
      exact self_chain_parseval ha i hz

end HarmonicMap
