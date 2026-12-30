module

public import HarmonicMap.Defs.SelfTransverse
import HarmonicMap.SixSphere.SelfTransverseComplement

/-!
# Parseval identity for the middle space of (TM)

III.2C.3, `main.tex` lines 11380–11440. The positive transverse
degrees give orthogonal isometric copies of the primitive spaces.
The remaining tangential field contributes its own squared norm.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Mass of the tangential coordinates and their orthogonal complement.
The absent tangential coordinate at transverse degree zero has coefficient zero. -/
theorem self_transverse_parseval {a : 𝔽} (ha : ‖a‖ = 1) {i : ℕ} {y : ℕ → 𝓛}
    (hy : ∀ p, y p ∈ selfChainBase a p) (hy₀ : y 0 = 0) {c : Fin 6 → 𝓛}
    (hc : ∀ k, c k ∈ sphericalHarmonic 5 i) (hz : selfModeContract c = 0)
    (hc₀ : selfModeAxis a c = 0) :
    let b := (∑ p ∈ range (i + 1), selfChainTangent a i p (y p)) + c
    (∑ k, ‖b k‖ ^ 2) = (∑ p ∈ range (i + 1), ‖y p‖ ^ 2) + ∑ k, ‖c k‖ ^ 2 := by
  intro b
  let z := ∑ p ∈ range (i + 1), selfChainTangent a i p (y p)
  have he (k : Fin 6) : z k = ∑ p ∈ range (i + 1), selfChainTangent a i p (y p) k :=
    Finset.sum_apply k (range (i + 1)) (fun p => selfChainTangent a i p (y p))
  have ho : ∑ k, ⟪z k, c k⟫ = 0 := by
    simp only [he, sum_inner]
    rw [sum_comm]
    exact sum_eq_zero fun p _ => self_transverse_orthogonal hc hz hc₀ p (y p)
  have hm : ∑ k, ‖z k‖ ^ 2 = ∑ p ∈ range (i + 1), ‖y p‖ ^ 2 := by
    simp only [he, ← real_inner_self_eq_norm_sq, sum_inner]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rcases Nat.eq_zero_or_pos p with rfl | hpos
    · simp [selfChainTangent, selfTransverseN, hy₀]
    have hp' := Nat.le_of_lt_succ (mem_range.mp hp)
    simp only [inner_sum]
    rw [sum_comm, sum_eq_single_of_mem p hp,
      self_transverse_inner ha hp' hp' hpos (hy p) (hy p), ite_eq_left rfl]
    intro r hr hrp
    rw [self_transverse_inner ha hp' (Nat.le_of_lt_succ (mem_range.mp hr)) hpos (hy p) (hy r),
      ite_eq_right hrp.symm]
  change (∑ k, ‖z k + c k‖ ^ 2) = _
  simp only [norm_add_sq_real, sum_add_distrib, ← mul_sum, ho, hm, mul_zero, add_zero]

end HarmonicMap
