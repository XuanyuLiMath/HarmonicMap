module

public import HarmonicMap.SixSphere.SelfTransverseComplement
import HarmonicMap.SixSphere.SelfModeSelection
import HarmonicMap.SixSphere.SelfChainSpan
import HarmonicMap.SixSphere.SelfChainInner

/-!
# Splitting off the remaining tangential space

III.2C.3, `main.tex` lines 11419–11440. Expand the axial component
in the scalar chains. The zero chain has vanishing coefficient, and
on every other chain one can divide by the tangential weight.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


private theorem zero_chain {a : 𝔽} (ha : ‖a‖ = 1) {i : ℕ}
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hz : selfModeContract b = 0) {x : ℕ → 𝓛} (hx : ∀ p, x p ∈ selfChainBase a p)
    (he : selfModeAxis a b = ∑ p ∈ range (i + 1), selfChainLift a p i (x p)) :
    x 0 = 0 := by
  have h := self_transverse_coordinate ha hb hz (Nat.zero_le i) (hx 0)
  have ht : selfTransverseN i 0 = 0 := by simp [selfTransverseN]
  rw [ht, zero_mul, he, inner_sum, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))] at h
  · rw [self_chain_inner ha (Nat.zero_le i) (Nat.zero_le i) (hx 0) (hx 0),
      ite_eq_left rfl, real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  · intro p hp hp₀
    rw [self_chain_inner ha (Nat.zero_le i) (Nat.le_of_lt_succ (mem_range.mp hp))
      (hx 0) (hx p), ite_eq_right hp₀.symm]

/-- A tangent's axial component is the sum of the axial components of chain tangents. -/
theorem self_transverse_span_axis {a : 𝔽} (ha : ‖a‖ = 1) {i : ℕ}
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hz : selfModeContract b = 0) :
    ∃ y : ℕ → 𝓛, (∀ p, y p ∈ selfChainBase a p) ∧ y 0 = 0 ∧
      selfModeAxis a b =
        ∑ p ∈ range (i + 1), selfModeAxis a (selfChainTangent a i p (y p)) := by
  obtain ⟨x, hx, he⟩ := self_chain_span a i (self_mode_axis_mem a hb)
  let y := fun p => (selfTransverseN i p)⁻¹ • x p
  have hy (p) : y p ∈ selfChainBase a p := Submodule.smul_mem _ _ (hx p)
  have hz₀ := zero_chain ha hb hz hx he
  have hy₀ : y 0 = 0 := by simp only [y, hz₀, smul_zero]
  refine ⟨y, hy, hy₀, he.trans (sum_congr rfl fun p hp => ?_)⟩
  rw [self_transverse_axis_tangent ha (Nat.le_of_lt_succ (mem_range.mp hp)) (hy p)]
  rcases Nat.eq_zero_or_pos p with h | h
  · subst p
    rw [hy₀, hz₀, map_zero, smul_zero]
  · unfold y
    rw [map_smul, smul_smul, mul_inv_cancel₀ (self_transverse_pos i h).ne', one_smul]

private theorem axis_sub_sum (a : 𝔽) (b : Fin 6 → 𝓛) (s : Finset ℕ)
    (u : ℕ → Fin 6 → 𝓛) :
    selfModeAxis a (b - ∑ p ∈ s, u p) =
      selfModeAxis a b - ∑ p ∈ s, selfModeAxis a (u p) := by
  simp only [selfModeAxis, Pi.sub_apply, Finset.sum_apply, smul_sub, smul_sum, sum_sub_distrib]
  rw [sum_comm]

private theorem contract_sub_sum (b : Fin 6 → 𝓛) (s : Finset ℕ)
    (u : ℕ → Fin 6 → 𝓛) :
    selfModeContract (b - ∑ p ∈ s, u p) =
      selfModeContract b - ∑ p ∈ s, selfModeContract (u p) := by
  simp only [selfModeContract, Pi.sub_apply, Finset.sum_apply, map_sub, map_sum, sum_sub_distrib]
  rw [sum_comm]

/-- Every tangential field is a sum of normalized transverse coordinates and a
tangential field whose axial component is zero. -/
theorem self_transverse_split {a : 𝔽} (ha : ‖a‖ = 1) {i : ℕ}
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hz : selfModeContract b = 0) :
    ∃ (y : ℕ → 𝓛) (c : Fin 6 → 𝓛), (∀ p, y p ∈ selfChainBase a p) ∧ y 0 = 0 ∧
      (∀ k, c k ∈ sphericalHarmonic 5 i) ∧ selfModeContract c = 0 ∧ selfModeAxis a c = 0 ∧
      b = (∑ p ∈ range (i + 1), selfChainTangent a i p (y p)) + c := by
  obtain ⟨y, hy, hy₀, he⟩ := self_transverse_span_axis ha hb hz
  let u := fun p => selfChainTangent a i p (y p)
  refine ⟨y, b - ∑ p ∈ range (i + 1), u p, hy, hy₀, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [Pi.sub_apply, Finset.sum_apply]
    exact Submodule.sub_mem _ (hb k) (Submodule.sum_mem _ fun p hp =>
      self_transverse_tangent_mem (Nat.le_of_lt_succ (mem_range.mp hp)) (hy p) k)
  · have hs : (∑ p ∈ range (i + 1), selfModeContract (u p)) = 0 :=
      sum_eq_zero fun p hp => self_transverse_tangent ha (Nat.le_of_lt_succ (mem_range.mp hp))
        (hy p)
    rw [contract_sub_sum, hz, hs, sub_self]
  · rw [axis_sub_sum]
    exact sub_eq_zero.mpr he
  · exact (add_sub_cancel (∑ p ∈ range (i + 1), u p) b).symm

end HarmonicMap
