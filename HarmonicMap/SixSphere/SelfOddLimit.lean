module

public import HarmonicMap.Defs.Harmonics
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-!
# Infinite series on the even-angular block

III.3B.2, `main.tex` lines 12213–12259. The diagonal sum ends one
index after the adjacent pairing sum. Both endpoints tend to
infinity, giving the same lower bound in the limit.
-/

open Filter Finset
open scoped Topology

public section

namespace HarmonicMap

private theorem odd_limit_tail (M C N E : ℕ → ℝ) (m : ℝ)
    (hM : Summable M) (hC : Summable C) (hN : Summable N) (hE : Summable E)
    (hp : ∀ n : ℕ, (∑ i ∈ range (n + 2), M i) + 2 * (∑ i ∈ range (n + 1), C i) ≤
      9.86 * (∑ i ∈ range (n + 2), N i) + 32.1 * m * N 0 +
      m * (∑ i ∈ range (n + 1), E i)) :
    (∑' i, M i) + 2 * (∑' i, C i) ≤
      9.86 * (∑' i, N i) + 32.1 * m * N 0 + m * (∑' i, E i) := by
  have h₁ := (hM.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).add
    ((hC.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul 2)
  have h₂ := (((hN.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).const_mul 9.86).add_const (32.1 * m * N 0)).add
      ((hE.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul m)
  exact le_of_tendsto_of_tendsto' h₁ h₂ hp

/-- Sum the estimate with degree three at sequence index zero. -/
theorem self_odd_limit (M C N : ℕ → ℝ) (m : ℝ)
    (hM : Summable M) (hC : Summable C) (hN : Summable N)
    (hEnergy : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * N i))
    (h₀ : M 0 + 2 * C 0 ≤
      (18 - 13.5 * (1 - m)) * N 0 + (17.72 + 18.9 * m) * N 1)
    (hp : ∀ n : ℕ, (∑ i ∈ range (n + 2), M (i + 1)) +
        2 * (∑ i ∈ range (n + 1), C (i + 1)) ≤
      9.86 * (∑ i ∈ range (n + 2), N (i + 1)) + 32.1 * m * N 1 +
      m * (∑ i ∈ range (n + 1), (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) *
        N (i + 2))) :
    (1 - m) * (13.5 * N 0 + 51 * N 1 +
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
  have ht := odd_limit_tail _ _ _ _ m ((summable_nat_add_iff 1).mpr hM)
    ((summable_nat_add_iff 1).mpr hC) sn ((summable_nat_add_iff 1).mpr sz) hp
  change (1 - m) * (13.5 * N 0 + 51 * N 1 + ∑' i, Z (i + 1)) ≤
    (18 * N 0 + ∑' i, D i) - (∑' i, M i) - 2 * (∑' i, C i)
  rw [he, sz.tsum_eq_zero_add, hZ, hM.tsum_eq_zero_add, hC.tsum_eq_zero_add]
  linarith only [h₀, ht]

end HarmonicMap
