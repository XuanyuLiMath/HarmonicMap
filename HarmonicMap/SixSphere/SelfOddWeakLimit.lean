module

public import HarmonicMap.Defs.Harmonics
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-!
# Weak-target series in (RE7)

III.3B.4, `main.tex` lines 12372–12422. After the first adjacent
pair, the scalar multiplier is the only deduction on the weak target.
The resulting tail from degree seven is nonnegative.
-/

open Filter Finset
open scoped Topology

public section

namespace HarmonicMap

/-- Sum the weak-target estimate with degree three at sequence index zero. -/
theorem self_odd_weak_limit (M C N : ℕ → ℝ) (A : ℝ)
    (hM : Summable M) (hC : Summable C) (hN : Summable N)
    (hEnergy : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * N i))
    (hN₀ : ∀ i, 0 ≤ N i)
    (h₀ : M 0 + 2 * C 0 ≤ 18 * N 0 - A + (68.72 - 0.671 * 34) * N 1)
    (hp : ∀ n : ℕ, (∑ i ∈ range (n + 2), M (i + 1)) +
        2 * (∑ i ∈ range (n + 1), C (i + 1)) ≤
      9.86 * (∑ i ∈ range (n + 2), N (i + 1))) :
    A + 0.671 * (34 * N 1 +
      ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * N (i + 2)) ≤
    (18 * N 0 + ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * N (i + 1)) -
      (∑' i, M i) - 2 * (∑' i, C i) := by
  let D := fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * N (i + 1)
  let Z := fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 47.78) * N (i + 1)
  have sn := (summable_nat_add_iff 1).mpr hN
  have sl : Summable (fun i => sphericalEigenvalue 6 (2 * i + 5) * N (i + 1)) :=
    (summable_nat_add_iff 1).mpr hEnergy
  have sz : Summable Z := ((sl.mul_left 2.33).sub (sn.mul_left 47.78)).congr fun i => by
    unfold Z
    ring
  have he : (∑' i, D i) = (∑' i, Z i) + 9.86 * (∑' i, N (i + 1)) := by
    rw [← tsum_mul_left, ← sz.tsum_add (sn.mul_left 9.86)]
    exact tsum_congr fun i => by unfold D Z; ring
  have hZ : Z 0 = 68.72 * N 1 := by norm_num [Z, sphericalEigenvalue]
  have hz : 0 ≤ ∑' i, Z (i + 1) := by
    refine tsum_nonneg fun i => mul_nonneg ?_ (hN₀ _)
    unfold sphericalEigenvalue
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]
  have sm := (summable_nat_add_iff 1).mpr hM
  have sc := (summable_nat_add_iff 1).mpr hC
  have h₁ := (sm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).add
    ((sc.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul 2)
  have h₂ := (sn.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).const_mul 9.86
  have ht := le_of_tendsto_of_tendsto' h₁ h₂ hp
  change A + 0.671 * (34 * N 1 + ∑' i, Z (i + 1)) ≤
    (18 * N 0 + ∑' i, D i) - (∑' i, M i) - 2 * (∑' i, C i)
  rw [he, sz.tsum_eq_zero_add, hZ, hM.tsum_eq_zero_add, hC.tsum_eq_zero_add]
  linarith only [h₀, ht, hz]

end HarmonicMap
