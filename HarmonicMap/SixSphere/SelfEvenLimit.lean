module

public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.ReductionRows
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

/-!
# The even pairing and its limit

III.3C.1, `main.tex` lines 12429–12469. Keep the degree-eight reserve
for the head of the even series. Bound the scalar pairings by the
energy of the corresponding tail.
-/

open Filter Finset
open scoped Topology

public section

namespace HarmonicMap

/-- The weighted even square-root series is bounded by the even energy. -/
theorem self_even_root {n : ℕ → ℝ} (hn : ∀ i, 0 ≤ n i)
    (hs : Summable fun j => sphericalEigenvalue 6 j * n j) :
    (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) *
      Real.sqrt (n (2 * i + 8) * n (2 * i + 8 + 2))) ≤
      ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) * n (2 * i + 8) := by
  let E := fun i : ℕ => sphericalEigenvalue 6 (2 * i + 8) * n (2 * i + 8)
  let R := fun i : ℕ => sphericalEigenvalue 6 (2 * i + 8) *
    Real.sqrt (n (2 * i + 8) * n (2 * i + 8 + 2))
  have se : Summable E := hs.comp_injective (i := fun i : ℕ => 2 * i + 8)
    (fun _ _ h => by simpa using h)
  have st := (summable_nat_add_iff 1).mpr se
  have hr (i : ℕ) : R i ≤ (E i + E (i + 1)) / 2 := by
    let j := 2 * i + 8
    have h : Real.sqrt (n j * n (j + 2)) ≤ (n j + n (j + 2)) / 2 := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num),
        by linarith only [sq_nonneg (n j - n (j + 2))]⟩
    refine (mul_le_mul_of_nonneg_left h (eig6_nonneg j)).trans ?_
    dsimp only [E]
    rw [show 2 * (i + 1) + 8 = j + 2 by dsimp [j]; omega, ← mul_div_assoc, mul_add]
    exact div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (eig6_mono (by omega)) (hn _))) (by norm_num)
  have sa := (se.add st).div_const 2
  have sr : Summable R := Summable.of_nonneg_of_le
    (fun i => mul_nonneg (eig6_nonneg _) (Real.sqrt_nonneg _)) hr sa
  have hsum := sr.tsum_le_tsum hr sa
  rw [tsum_div_const, se.tsum_add st] at hsum
  have h₀ := se.tsum_eq_zero_add
  change (∑' i, R i) ≤ ∑' i, E i
  have he : 0 ≤ E 0 := mul_nonneg (eig6_nonneg _) (hn _)
  linarith only [hsum, h₀, he]

/-- The even interaction limit, with index zero at round degree six. -/
theorem self_even_limit (M C N : ℕ → ℝ) (m : ℝ)
    (hM : Summable M) (hC : Summable C) (hN : Summable N)
    (hE : Summable (fun i => sphericalEigenvalue 6 (2 * i + 8) * N (i + 1)))
    (hp : ∀ n : ℕ, (∑ i ∈ range (n + 2), M i) + 2 * (∑ i ∈ range (n + 1), C i) ≤
        9.86 * (∑ i ∈ range (n + 2), N i) + 2 * (63.3 * m * Real.sqrt (N 0 * N 1)) +
      (∑ i ∈ range (n + 1), ((1.406 + m) * sphericalEigenvalue 6 (2 * i + 8) - 78.56) *
        N (i + 1)) - (67 + 27 * m) * N 1) :
    (∑' i, M i) + 2 * (∑' i, C i) ≤
      9.86 * (∑' i, N i) + 2 * (63.3 * m * Real.sqrt (N 0 * N 1)) +
      ((1.406 + m) * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) * N (i + 1)) -
        78.56 * (∑' i, N (i + 1))) - (67 + 27 * m) * N 1 := by
  let D := fun i => ((1.406 + m) * sphericalEigenvalue 6 (2 * i + 8) - 78.56) * N (i + 1)
  have ht := (summable_nat_add_iff 1).mpr hN
  have hd : Summable D := ((hE.mul_left (1.406 + m)).sub (ht.mul_left 78.56)).congr
    fun i => by dsimp [D]; ring
  have he : (∑' i, D i) = (1.406 + m) *
      (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) * N (i + 1)) -
        78.56 * (∑' i, N (i + 1)) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hE.mul_left _).tsum_sub (ht.mul_left _)]
    exact tsum_congr fun i => by dsimp [D]; ring
  have h₁ := (hM.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)).add
    ((hC.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).const_mul 2)
  have h₂ := ((((hN.hasSum.tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 2)).const_mul 9.86).add_const
      (2 * (63.3 * m * Real.sqrt (N 0 * N 1)))).add
        (hd.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))).sub_const
          ((67 + 27 * m) * N 1)
  rw [← he]
  exact le_of_tendsto_of_tendsto' h₁ h₂ hp

end HarmonicMap
