module

public import HarmonicMap.SixSphere.SelfBlockPad
import HarmonicMap.SixSphere.SelfTransverseModes
import HarmonicMap.SixSphere.SelfTransverseOuter
import HarmonicMap.SixSphere.SelfTransverseSplit
import HarmonicMap.SixSphere.SelfTransverseParseval

/-!
# The orthogonal decomposition for (TM)

III.2C.3, `main.tex` lines 11380–11440. The three sums of primitive
coordinates and the tangential complement recover an arbitrary vector
harmonic, including constants. The mass is exactly the sum of their
squared norms. The common summation range may be enlarged.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


private theorem combine {E : Type*} [AddCommMonoid E] (b A N L c s : E)
    (hb : b = A + (N + c) + L) (hs : A + N + L = s) : b = s + c := by
  rw [hb, ← hs, ← add_assoc, add_right_comm (A + N) c L]

/-- The chain coordinates and the remaining tangential field, with Parseval's identity. -/
theorem self_block_expansion {a : 𝔽} (ha : ‖a‖ = 1) {i n : ℕ} (hn : i + 2 ≤ n)
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i) :
    ∃ (u : ℕ → Fin 3 → 𝓛) (c : Fin 6 → 𝓛),
      (∀ p, selfBlockValid a i p (u p)) ∧
      (∀ k, c k ∈ sphericalHarmonic 5 i) ∧ selfModeContract c = 0 ∧ selfModeAxis a c = 0 ∧
      b = (∑ p ∈ range n, selfBlockField a i p (u p)) + c ∧
      (∑ k, ‖b k‖ ^ 2) = (∑ p ∈ range n, selfBlockMass (u p)) + ∑ k, ‖c k‖ ^ 2 := by
  obtain ⟨φ, ψ, N, hφ, hψ, h₀, hN, hz, he, hm⟩ := self_transverse_modes hb
  obtain ⟨x, hx, hx₁, hx₂⟩ := self_transverse_raise_span ha hφ
  obtain ⟨z, hz', hz₁, hz₂⟩ := self_transverse_lower_span ha (i := i) hψ h₀
  obtain ⟨y, c, hy, hy₀, hc, hcz, hca, hy₁⟩ := self_transverse_split ha hN hz
  have hy₂ := self_transverse_parseval ha hy hy₀ hc hcz hca
  obtain ⟨u, hu, hf, hu'⟩ := self_block_pad hn hx hy hy₀ hz'
  refine ⟨u, c, hu, hc, hcz, hca, ?_, ?_⟩
  · rw [hx₁, hy₁, hz₁] at he
    exact combine _ _ _ _ _ _ he hf
  · rw [hx₂, hy₁, hy₂, hz₂] at hm
    exact combine _ _ _ _ _ _ hm hu'

end HarmonicMap
