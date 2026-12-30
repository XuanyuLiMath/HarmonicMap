module

public import HarmonicMap.Defs.Harmonics
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-!
# Strong-target series for odd angular degrees

III.3B.3, `main.tex` lines 12261–12370. Separate the coefficient
at degree five and sum the skew charges together with the retained
energy from degree seven onward.
-/

open Filter Finset
open scoped Topology

public section

namespace HarmonicMap

/-- Sum the strong odd-angular estimate with degree three at index zero. -/
theorem self_odd_strong_limit (M C N : ℕ → ℝ) (A v : ℝ)
    (hM : Summable M) (hC : Summable C) (hN : Summable N)
    (hEnergy : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * N i))
    (h₀ : M 0 + 2 * C 0 ≤ 18 * N 0 - A + (68.72 - 31.1 * v) * N 1)
    (hp : ∀ n : ℕ, (∑ i ∈ range (n + 2), M (i + 1)) +
        2 * (∑ i ∈ range (n + 1), C (i + 1)) ≤
      9.86 * (∑ i ∈ range (n + 2), N (i + 1)) + 31.1 * v * N 1 +
      (∑ i ∈ range (n + 1), (1.73 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) *
        N (i + 2))) :
    A + 0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * N (i + 2)) ≤
    (18 * N 0 + ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * N (i + 1)) -
      (∑' i, M i) - 2 * (∑' i, C i) := by
  let D := fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 37.92) * N (i + 1)
  let Z := fun i => (2.33 * sphericalEigenvalue 6 (2 * i + 5) - 47.78) * N (i + 1)
  let E := fun i => sphericalEigenvalue 6 (2 * i + 7) * N (i + 2)
  let B := fun i => (1.73 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * N (i + 2)
  have sn := (summable_nat_add_iff 1).mpr hN
  have sl : Summable (fun i => sphericalEigenvalue 6 (2 * i + 5) * N (i + 1)) :=
    (summable_nat_add_iff 1).mpr hEnergy
  have sz : Summable Z := ((sl.mul_left 2.33).sub (sn.mul_left 47.78)).congr fun i => by
    unfold Z
    ring
  have hd : (∑' i, D i) = (∑' i, Z i) + 9.86 * (∑' i, N (i + 1)) := by
    rw [← tsum_mul_left, ← sz.tsum_add (sn.mul_left 9.86)]
    exact tsum_congr fun i => by unfold D Z; ring
  have hZ : Z 0 = 68.72 * N 1 := by norm_num [Z, sphericalEigenvalue]
  have se : Summable E := (summable_nat_add_iff 2).mpr hEnergy
  have sb : Summable B := (((summable_nat_add_iff 1).mpr sz).sub (se.mul_left 0.60)).congr
    fun i => by
      change (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * N (i + 2) - 0.60 * E i = B i
      unfold E B
      ring
  have hz : (∑' i, Z (i + 1)) = (∑' i, B i) + 0.60 * (∑' i, E i) := by
    rw [← tsum_mul_left, ← sb.tsum_add (se.mul_left 0.60)]
    refine tsum_congr fun i => ?_
    change (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * N (i + 2) = B i + 0.60 * E i
    unfold E B
    ring
  have sm := (summable_nat_add_iff 1).mpr hM
  have sc := (summable_nat_add_iff 1).mpr hC
  have h₁ := (sm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).add
    ((sc.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul 2)
  have h₂ := (((sn.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).const_mul 9.86).add_const (31.1 * v * N 1)).add
      (sb.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have ht := le_of_tendsto_of_tendsto' h₁ h₂ hp
  change A + 0.60 * (∑' i, E i) ≤
    (18 * N 0 + ∑' i, D i) - (∑' i, M i) - 2 * (∑' i, C i)
  rw [hd, sz.tsum_eq_zero_add, hZ, hz, hM.tsum_eq_zero_add, hC.tsum_eq_zero_add]
  linarith only [h₀, ht]

end HarmonicMap
