module

public import HarmonicMap.SixSphere.SelfZonalTail
public import HarmonicMap.Defs.SelfLK
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
# The first two squares of the even tail

III.6B.2 of `main.tex`. The high residual has the same coefficients
as the original function from degree four on. Removing degree two
changes only the first transformed square in this tail.
-/

public section

namespace HarmonicMap

/-- The first square changes by an explicit mixed term. The first two control modes 4 and 6. -/
theorem self_lk_squares {F H : ℕ → ℝ} (hz : H 2 = 0) (he : ∀ j, 4 ≤ j → H j = F j)
    {U S : ℝ}
    (hu : HasSum (fun i => selfZonalH F (2 * i + 4) ^ 2) U)
    (hs : HasSum (fun i => selfZonalH H (2 * i + 4) ^ 2) S) :
    let n := F 2
    let x := F 4
    let y := F 6
    let A := selfZonalA 4 * x
    U = S + (A - selfZonalD 4 * n) ^ 2 - A ^ 2 ∧
      A ^ 2 + (selfZonalA 6 * y - selfZonalD 6 * x) ^ 2 ≤ S := by
  intro n x y A
  have h₄ : selfZonalH H 4 = A := by
    unfold selfZonalH
    rw [show 4 - 2 = (2 : ℕ) by decide, hz, mul_zero, sub_zero, he _ le_rfl]
  have h₆ : selfZonalH H 6 = selfZonalA 6 * y - selfZonalD 6 * x := by
    unfold selfZonalH
    rw [he 6 (by decide), show 6 - 2 = (4 : ℕ) by decide, he _ le_rfl]
  have hu' := (hasSum_nat_add_iff' 1).mpr hu
  have hs' := (hasSum_nat_add_iff' 1).mpr hs
  simp only [Finset.sum_range_one, mul_zero, zero_add, h₄] at hs' hu'
  have ht : U - selfZonalH F 4 ^ 2 = S - A ^ 2 := by
    refine hu'.unique (hs'.congr_fun fun j => ?_)
    dsimp only [selfZonalH]
    rw [he _ (by omega), he _ (by omega)]
  have h₁ : selfZonalH F 4 = A - selfZonalD 4 * n := rfl
  rw [h₁] at ht
  refine ⟨by linarith only [ht], ?_⟩
  have ht' := (hasSum_nat_add_iff' 2).mpr hs
  have hn := hasSum_le (fun i => sq_nonneg _) hasSum_zero ht'
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd,
    Nat.reduceMul, h₄, h₆] at hn
  exact sub_nonneg.mp hn

end HarmonicMap
