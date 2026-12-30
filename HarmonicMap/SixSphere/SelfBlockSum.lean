module

public import HarmonicMap.SixSphere.SelfBlockPair
public import HarmonicMap.SixSphere.SelfBlockComplement

/-!
# Summing the angular matrix over the transverse degrees

III.2C.3, `main.tex` lines 11380–11442. The scalar chains are
independent and there are no mixed terms with the two tangential
complements. This identity is valid over any common finite index set.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


private theorem sum_diagonal {a : 𝔽} (ha : ‖a‖ = 1) {i : ℕ} (s : Finset ℕ)
    {u v : ℕ → Fin 3 → 𝓛} (hu : ∀ p, selfBlockValid a i p (u p))
    (hv : ∀ p, selfBlockValid a (i + 1) p (v p)) (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a)
      (∑ p ∈ s, selfBlockField a i p (u p)) (∑ p ∈ s, selfBlockField a (i + 1) p (v p)) =
        ∑ p ∈ s, selfBlockForm i p w d e (u p) (v p) := by
  rw [self_mode_sum_left]
  refine sum_congr rfl fun p hp => ?_
  rw [self_mode_sum_right, sum_eq_single_of_mem p hp]
  · rw [self_block_pair ha (hu p) (hv p), ite_eq_left rfl]
  · intro r _ hr
    rw [self_block_pair ha (hu p) (hv r), ite_eq_right hr.symm]

/-- Matrix (TM) on the full finite sum, plus the independent complement. -/
theorem self_block_sum {a : 𝔽} (ha : ‖a‖ = 1) {i : ℕ} (s : Finset ℕ)
    {u v : ℕ → Fin 3 → 𝓛} (hu : ∀ p, selfBlockValid a i p (u p))
    (hv : ∀ p, selfBlockValid a (i + 1) p (v p)) {b c : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 i) (hbz : selfModeContract b = 0)
    (hba : selfModeAxis a b = 0) (hc : ∀ k, c k ∈ sphericalHarmonic 5 (i + 1))
    (hcz : selfModeContract c = 0) (hca : selfModeAxis a c = 0) (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a)
      ((∑ p ∈ s, selfBlockField a i p (u p)) + b)
      ((∑ p ∈ s, selfBlockField a (i + 1) p (v p)) + c) =
        (∑ p ∈ s, selfBlockForm i p w d e (u p) (v p)) +
          selfModeInteraction (w • a) (d • a) (e • a) b c := by
  have hl : selfModeInteraction (w • a) (d • a) (e • a) b
      (∑ p ∈ s, selfBlockField a (i + 1) p (v p)) = 0 := by
    rw [self_mode_sum_right]
    exact sum_eq_zero fun p _ => self_block_complement_left ha hb hbz hba (hv p) w d e
  have hr : selfModeInteraction (w • a) (d • a) (e • a)
      (∑ p ∈ s, selfBlockField a i p (u p)) c = 0 := by
    rw [self_mode_sum_left]
    exact sum_eq_zero fun p _ => self_block_complement_right ha hc hcz hca (hu p) w d e
  rw [self_mode_add_left, self_mode_add_right, self_mode_add_right, hl, hr,
    sum_diagonal ha s hu hv, add_zero, zero_add]

end HarmonicMap
