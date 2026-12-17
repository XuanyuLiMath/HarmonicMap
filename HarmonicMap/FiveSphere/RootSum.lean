module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Module

/-!
# Lower bounds for a sum of square roots from partial sums

`main.tex` lines 669–678.
-/

@[expose] public section

namespace HarmonicMap

/-- **Lower bounds from partial sums** (`main.tex` lines 670–678). If `0 ≤ z_0 ≤ z_1 ≤ ⋯`,
`0 = P_0 ≤ P_1 ≤ ⋯` and `P_i ≤ z_0 + ⋯ + z_{i-1}`, then
`∑ √(P_{i+1} - P_i) ≤ ∑ √z_i`. The increments of `P` need no ordering. -/
theorem sum_sqrt_sub_le_sum_sqrt {m : ℕ} {z P : ℕ → ℝ} (hz0 : ∀ i < m, 0 ≤ z i)
    (hz : ∀ i j, i ≤ j → j < m → z i ≤ z j) (hP0 : P 0 = 0) (hP : ∀ i < m, P i ≤ P (i + 1))
    (hle : ∀ i ≤ m, P i ≤ ∑ j ∈ Finset.range i, z j) :
    ∑ i ∈ Finset.range m, √(P (i + 1) - P i) ≤ ∑ i ∈ Finset.range m, √(z i) := by
  -- `P` is nonnegative
  have hPnn : ∀ i ≤ m, 0 ≤ P i := by
    intro i
    induction i with
    | zero => intro _; exact hP0.ge
    | succ i ih => intro hi; exact (ih (by omega)).trans (hP i (by omega))
  -- the deficit `∑_{j < i} z_j - P_i`, weighted with any `w ≤ 1 / (2 √z_{i-1})`, can be added
  have key : ∀ i ≤ m, ∀ w : ℝ, 0 ≤ w → (∀ j < i, 2 * w * √(z j) ≤ 1) →
      ∑ j ∈ Finset.range i, √(P (j + 1) - P j) + w * (∑ j ∈ Finset.range i, z j - P i)
        ≤ ∑ j ∈ Finset.range i, √(z j) := by
    intro i
    induction i with
    | zero => intro _ w _ _; simp [hP0]
    | succ i ih =>
      intro hi w hw hwz
      have hzi := hz0 i (by omega)
      rcases hzi.eq_or_lt with h0 | hpos
      · -- all entries up to `i` vanish
        have hz' : ∀ j ∈ Finset.range (i + 1), z j = 0 := fun j hj =>
          le_antisymm ((hz j i (by simpa [Nat.lt_succ_iff] using hj) (by omega)).trans h0.ge)
            (hz0 j (by have := Finset.mem_range.mp hj; omega))
        have hP' : ∀ j ≤ i + 1, P j = 0 := by
          intro j hj
          refine le_antisymm ((hle j (by omega)).trans (le_of_eq ?_)) (hPnn j (by omega))
          exact Finset.sum_eq_zero fun k hk =>
            hz' k (Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
        rw [Finset.sum_eq_zero hz', hP' (i + 1) le_rfl, sub_zero, mul_zero, add_zero]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [hP' (j + 1) (by omega), hP' j (by omega), sub_zero, Real.sqrt_zero]
        exact Real.sqrt_nonneg _
      · have hs : 0 < √(z i) := Real.sqrt_pos.mpr hpos
        obtain ⟨w', hw'⟩ : ∃ w', w' = 1 / (2 * √(z i)) := ⟨_, rfl⟩
        have hw'0 : 0 < w' := by rw [hw']; positivity
        have hw'1 : 2 * w' * √(z i) = 1 := by
          rw [hw']
          field_simp
        have hww : w ≤ w' := by
          have := hwz i (Nat.lt_succ_self i)
          nlinarith
        have h1 := ih (by omega) w' hw'0.le fun j hj => by
          have := Real.sqrt_le_sqrt (hz j i hj.le (by omega))
          nlinarith
        have hT : 0 ≤ ∑ j ∈ Finset.range (i + 1), z j - P (i + 1) := by
          linarith [hle (i + 1) hi]
        have h2 := mul_le_mul_of_nonneg_right hww hT
        -- the tangent line of `√` at `z_i`
        have hδ : 0 ≤ P (i + 1) - P i := sub_nonneg.mpr (hP i (by omega))
        have h3 : √(P (i + 1) - P i) + w' * (z i - (P (i + 1) - P i)) ≤ √(z i) := by
          have e1 := Real.mul_self_sqrt hδ
          have e2 := Real.mul_self_sqrt hzi
          obtain ⟨α, hα⟩ : ∃ α, α = √(P (i + 1) - P i) := ⟨_, rfl⟩
          obtain ⟨β, hβ⟩ : ∃ β, β = √(z i) := ⟨_, rfl⟩
          rw [← hα] at e1 ⊢
          rw [← hβ] at e2 hw'1 hs ⊢
          rw [← e1, ← e2]
          have e3 : w' * (β * β - α * α) = w' * (β - α) * (β + α) := by ring
          nlinarith [mul_nonneg hw'0.le (sq_nonneg (β - α))]
        rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => √(z j))]
        rw [Finset.sum_range_succ] at h2 ⊢
        nlinarith
  have := key m le_rfl 0 le_rfl fun j _ => by simp
  simpa using this

end HarmonicMap
