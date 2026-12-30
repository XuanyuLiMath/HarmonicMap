module

public import HarmonicMap.SixSphere.SelfChainDown

/-!
# Orthogonality and normalization of scalar chains

III.2C.3, `main.tex` lines 11380–11439. Transferring a step across the
pairing preserves the inner product in one chain. At the first degree
of a different chain the incoming coefficient vanishes.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem chain_inner_step {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ}
    (hp : p ≤ i) (hr : r ≤ i + 1) {x y : 𝓛} (hx : x ∈ selfChainBase a p)
    (hy : y ∈ selfChainBase a r) :
    ⟪selfChainLift a p (i + 1) x, selfChainLift a r (i + 1) y⟫ =
      (selfChainWeight i p)⁻¹ *
        (selfChainWeight i r * ⟪selfChainLift a p i x, selfChainLift a r i y⟫) := by
  rw [self_chain_lift a hp, real_inner_smul_left,
    self_chain_adjoint a (self_chain_mem hp hx) (self_chain_mem hr hy),
    self_chain_down ha hr hy, real_inner_smul_right]

/-- Lifts from the same starting degree preserve inner products, and distinct chains
are orthogonal at every common degree. -/
theorem self_chain_inner {a : 𝔽} (ha : ‖a‖ = 1) {i p r : ℕ} (hp : p ≤ i) (hr : r ≤ i)
    {x y : 𝓛} (hx : x ∈ selfChainBase a p) (hy : y ∈ selfChainBase a r) :
    ⟪selfChainLift a p i x, selfChainLift a r i y⟫ =
      if p = r then ⟪x, y⟫ else 0 := by
  induction i with
  | zero =>
    have hp₀ := Nat.eq_zero_of_le_zero hp
    have hr₀ := Nat.eq_zero_of_le_zero hr
    subst p r
    rw [self_chain_start, self_chain_start, ite_eq_left rfl]
  | succ i ih =>
    rcases eq_or_lt_of_le hp with h | h
    · subst p
      rcases eq_or_lt_of_le hr with h | h
      · subst r
        rw [self_chain_start, self_chain_start, ite_eq_left rfl]
      · rw [ite_eq_right h.ne', real_inner_comm,
          chain_inner_step ha (Nat.le_of_lt_succ h) hp hy hx, self_chain_boundary,
          zero_mul, mul_zero]
    have hp' := Nat.le_of_lt_succ h
    rw [chain_inner_step ha hp' hr hx hy]
    rcases eq_or_lt_of_le hr with h' | h'
    · subst r
      rw [self_chain_boundary, zero_mul, mul_zero, ite_eq_right h.ne]
    rw [ih hp' (Nat.le_of_lt_succ h')]
    by_cases he : p = r
    · subst r
      rw [inv_mul_cancel_left₀ (self_chain_pos hp').ne']
    · rw [ite_eq_right he, mul_zero, mul_zero]

end HarmonicMap
