module

public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Recovering equality in each angular energy bound

III.2A.1 and III.4F.1 of `main.tex`. Both orders of summation of the round energies give
the total Dirichlet integral. A strict loss in one column is impossible.
-/

public section

namespace HarmonicMap

/-- A common total forces equality in all the angular estimates of (WH4). -/
theorem self_cyl_columns {A B : ℕ → ℝ} {C : ℕ → ℕ → ℝ} {L : ℝ}
    (ha : HasSum A L) (hb : HasSum B L) (hc : ∀ j i, 0 ≤ C j i)
    (hz : ∀ j i, j < i → C j i = 0)
    (hr : ∀ j, (∑ i ∈ Finset.range (j + 1), C j i) = B j)
    (hle : ∀ i, A i ≤ ∑' j, C j i) (i : ℕ) : HasSum (fun j => C j i) (A i) := by
  have h (j : ℕ) : HasSum (C j) (B j) := by
    rw [← hr j]
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    exact hz j k (lt_of_not_ge fun hkj => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj)))
  have hs : Summable (Function.uncurry C) :=
    (summable_prod_of_nonneg (fun p => hc p.1 p.2)).mpr
      ⟨fun j => (h j).summable, hb.summable.congr fun j => (h j).tsum_eq.symm⟩
  have ht : (∑' k, ∑' j, C j k) = L :=
    hs.tsum_comm.trans ((tsum_congr fun j => (h j).tsum_eq).trans hb.tsum_eq)
  have he : A i = ∑' j, C j i := by
    refine (hle i).eq_of_not_lt fun hlt => ?_
    have hlt' := Summable.tsum_lt_tsum hle hlt ha.summable hs.prod_symm.prod
    exact (ha.tsum_eq.trans ht.symm).not_lt hlt'
  rw [he]
  exact (hs.prod_symm.prod_factor i).hasSum

end HarmonicMap
