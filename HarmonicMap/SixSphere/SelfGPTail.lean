module

public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The odd tail in the strong trace estimate

III.4A.5, `main.tex` lines 13945–13952. After degree three every
weight in (RE7) is at least 34. The excess over the retained
fraction therefore covers the unweighted mass of the tail.
-/

public section

namespace HarmonicMap

/-- Extract the common mass term from (RE7) and retain the weighted remainder. -/
theorem self_gp_tail (Z N : ℕ → ℝ) {θ s t : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hs' : s ≤ 0.60 * t) (hz : HasSum (fun i => Z i ^ 2) θ) (hN : ∀ i, Z i ^ 2 ≤ N i)
    (hE : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * N i)) (hn : Summable N) :
    let E := fun i : ℕ => 2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78
    let T := 34 * N 1 + ∑' i, E i * N (i + 2)
    let R := 34 * Z 1 ^ 2 + ∑' i, E i * Z (i + 2) ^ 2
    Summable (fun i => E i * Z (i + 2) ^ 2) ∧
      6 * (t - s) * θ + s * (6 * Z 0 ^ 2 + R) + 0.671 * t * (T - R) ≤
        6 * t * Z 0 ^ 2 + 0.671 * t * T := by
  intro E T R
  have he (i : ℕ) : 34 ≤ E i := by
    have h : 84 ≤ sphericalEigenvalue 6 (2 * i + 7) :=
      le_trans (by norm_num [sphericalEigenvalue]) (eig6_mono (i := 7) (by omega))
    unfold E
    linarith only [h]
  have he₀ (i : ℕ) : 0 ≤ E i := le_trans (by norm_num) (he i)
  have se : Summable (fun i => sphericalEigenvalue 6 (2 * i + 7) * N (i + 2)) :=
    (summable_nat_add_iff 2).mpr hE
  have sn := (summable_nat_add_iff 2).mpr hn
  have st : Summable (fun i => E i * N (i + 2)) := by
    refine ((se.mul_left 2.33).sub (sn.mul_left 47.78)).congr fun i => ?_
    unfold E
    rw [sub_mul, mul_assoc]
  have sr : Summable (fun i => E i * Z (i + 2) ^ 2) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (he₀ i) (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_left (hN _) (he₀ i)) st
  refine ⟨sr, ?_⟩
  have sz := (summable_nat_add_iff 2).mpr hz.summable
  have hR : 34 * (θ - Z 0 ^ 2) ≤ R := by
    have hsum := (sz.mul_left 34).tsum_le_tsum
      (fun i => mul_le_mul_of_nonneg_right (he i) (sq_nonneg _)) sr
    rw [tsum_mul_left] at hsum
    rw [← hz.tsum_eq, ← hz.summable.sum_add_tsum_nat_add 2,
      Finset.sum_range_succ, Finset.sum_range_one]
    unfold R
    linarith only [hsum]
  have hm : 0 ≤ θ - Z 0 ^ 2 :=
    sub_nonneg.mpr (le_hasSum hz 0 fun _ _ => sq_nonneg _)
  have hc : 6 * (t - s) ≤ (0.671 * t - s) * 34 := by linarith only [ht, hs']
  have hp : 0 ≤ 0.671 * t - s := by linarith only [hs, hs']
  linarith only [mul_le_mul_of_nonneg_right hc hm, mul_le_mul_of_nonneg_left hR hp]

end HarmonicMap
