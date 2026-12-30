module

public import HarmonicMap.SixSphere.SelfBlockExpansion
import HarmonicMap.SixSphere.SelfModeSplit
import HarmonicMap.SixSphere.SelfTransverseOuter
import HarmonicMap.SixSphere.SelfTransverseSplit
import HarmonicMap.SixSphere.SelfTransverseParseval
import Mathlib.Tactic.Ring

/-!
# Transverse expansion with the lowering mass retained

III.5B.3 of `main.tex`, (HT4). For a positive angular degree the
third coordinate of each block records the lowering part. Its
squared norm is needed separately in the degree-three charge.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem ht_components {i : ℕ} {b : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 (i + 1)) :
    let φ := (selfModeU (i + 1))⁻¹ • ∑ k, degreeStep 5 (i + 2) k (b k)
    let ψ := (selfModeV (i + 1))⁻¹ • ∑ k, degreeStep 5 i k (b k)
    ∃ N : Fin 6 → 𝓛, φ ∈ sphericalHarmonic 5 (i + 2) ∧ ψ ∈ sphericalHarmonic 5 i ∧
      (∀ k, N k ∈ sphericalHarmonic 5 (i + 1)) ∧ selfModeContract N = 0 ∧
      b = selfModeEmbed (i + 1) (selfModeU (i + 1)) φ + N +
        selfModeEmbed (i + 1) (selfModeV (i + 1)) ψ ∧
      (∑ k, ‖b k‖ ^ 2) = ‖φ‖ ^ 2 + (∑ k, ‖N k‖ ^ 2) + ‖ψ‖ ^ 2 := by
  have hv : selfModeV (i + 1) = Real.sqrt (((i : ℝ) + 4) / (2 * i + 4)) := by
    simp only [selfModeV, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  rw [hv]
  intro φ ψ
  let A := selfModeEmbed (i + 1) (selfModeU (i + 1)) φ
  let L := selfModeEmbed (i + 1) (Real.sqrt (((i : ℝ) + 4) / (2 * i + 4))) ψ
  let N := b - (A + L)
  obtain ⟨hφ, hψ, -, -, -, -, hN, -, -, hz, -, -, -, -, -, hm⟩ := self_mode_split i hb
  refine ⟨N, hφ, hψ, hN, hz, ?_, hm.trans (add_right_comm _ _ _)⟩
  change b = A + (b - (A + L)) + L
  rw [add_right_comm A, add_comm (A + L), sub_add_cancel]

private theorem ht_recombine {E : Type*} [AddCommMonoid E] {b A N L c s : E}
    (hb : b = A + (N + c) + L) (hs : A + N + L = s) : b = s + c := by
  rw [hb, ← hs, ← add_assoc, add_right_comm (A + N) c L]

/-- Block expansion at positive degree with Parseval identities for the full
field and for both normalized outer coordinates. -/
theorem self_ht_expansion_outer {a : 𝔽} (ha : ‖a‖ = 1) {i n : ℕ} (hn : i + 1 + 2 ≤ n)
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 (i + 1)) :
    ∃ (u : ℕ → Fin 3 → 𝓛) (c : Fin 6 → 𝓛),
      (∀ p, selfBlockValid a (i + 1) p (u p)) ∧
      (∀ k, c k ∈ sphericalHarmonic 5 (i + 1)) ∧ selfModeContract c = 0 ∧
      selfModeAxis a c = 0 ∧
      b = (∑ p ∈ range n, selfBlockField a (i + 1) p (u p)) + c ∧
      (∑ k, ‖b k‖ ^ 2) = (∑ p ∈ range n, selfBlockMass (u p)) + ∑ k, ‖c k‖ ^ 2 ∧
      ‖(selfModeV (i + 1))⁻¹ • (∑ k, degreeStep 5 i k (b k))‖ ^ 2 =
        ∑ p ∈ range n, ‖u p 2‖ ^ 2 ∧
      ‖(selfModeU (i + 1))⁻¹ • (∑ k, degreeStep 5 (i + 2) k (b k))‖ ^ 2 =
        ∑ p ∈ range n, ‖u p 0‖ ^ 2 := by
  obtain ⟨N, hφ, hψ, hN, hz, he, hm⟩ := ht_components hb
  obtain ⟨x, hx, hx₁, hx₂⟩ := self_transverse_raise_span ha (i := i + 1) hφ
  obtain ⟨z, hz', hz₁, hz₂⟩ :=
    self_transverse_lower_span ha (i := i + 1) hψ (fun h => (Nat.succ_ne_zero i h).elim)
  obtain ⟨y, c, hy, hy₀, hc, hcz, hca, hy₁⟩ := self_transverse_split ha hN hz
  have hy₂ := self_transverse_parseval ha hy hy₀ hc hcz hca
  obtain ⟨u, hu, hf, hu', hl, hr⟩ := self_block_pad_outer hn hx hy hy₀ hz'
  refine ⟨u, c, hu, hc, hcz, hca, ?_, ?_, hz₂.trans hl, hx₂.trans hr⟩
  · exact ht_recombine
      (he.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hx₁ hy₁) hz₁)) hf
  · have hNy := (congrArg (fun v : Fin 6 → 𝓛 => ∑ k, ‖v k‖ ^ 2) hy₁).trans hy₂
    exact ht_recombine
      (hm.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) hx₂ hNy) hz₂)) hu'

/-- Block expansion at positive degree with Parseval identities for the full
field and for its normalized lowering coordinate. -/
theorem self_ht_expansion {a : 𝔽} (ha : ‖a‖ = 1) {i n : ℕ} (hn : i + 1 + 2 ≤ n)
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 (i + 1)) :
    ∃ (u : ℕ → Fin 3 → 𝓛) (c : Fin 6 → 𝓛),
      (∀ p, selfBlockValid a (i + 1) p (u p)) ∧
      (∀ k, c k ∈ sphericalHarmonic 5 (i + 1)) ∧ selfModeContract c = 0 ∧
      selfModeAxis a c = 0 ∧
      b = (∑ p ∈ range n, selfBlockField a (i + 1) p (u p)) + c ∧
      (∑ k, ‖b k‖ ^ 2) = (∑ p ∈ range n, selfBlockMass (u p)) + ∑ k, ‖c k‖ ^ 2 ∧
      ‖(selfModeV (i + 1))⁻¹ • (∑ k, degreeStep 5 i k (b k))‖ ^ 2 =
        ∑ p ∈ range n, ‖u p 2‖ ^ 2 := by
  obtain ⟨u, c, hu, hc, hz, ha', he, hm, hl, -⟩ := self_ht_expansion_outer ha hn hb
  exact ⟨u, c, hu, hc, hz, ha', he, hm, hl⟩

end HarmonicMap
