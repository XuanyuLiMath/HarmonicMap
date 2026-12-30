module

public import HarmonicMap.Analysis.EvenAbsorption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Summing the adjacent costs in (J7)

III.1.20, `main.tex` lines 9189–9196. Separate the pairs starting
at four and six. Each subsequent pair uses eleven percent of the lower
eigenvalue at each end. Degree eight meets just one of these pairs, so
its diagonal coefficient also covers the charge from degree six.
-/

public section

namespace HarmonicMap

/-- Stated once for its uses here and in `SelfG15HighPair`. -/
theorem self_g_twelve_pair_ge {q q' u v A c : ℝ} (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : |A| ≤ c * Real.sqrt (q * q'))
    (hc : c ^ 2 ≤ 4 * u * v) : -(u * q + v * q') ≤ A := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hA 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hq hq')] at h
  simpa only [one_mul] using pairing_ge (A := 1) hq hq' hu hv h
    (by simpa only [one_pow, one_mul] using hc)

private theorem g_twelve_high_tail {q A : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j)
    (hs : Summable q) (he : Summable fun j => sphericalEigenvalue 6 j * q j)
    (hA : Summable A) (hp : ∀ j, 8 ≤ j →
      |A j| ≤ 0.22 * sphericalEigenvalue 6 j * Real.sqrt (q j * q (j + 2))) :
    0 ≤ (∑' i : ℕ, (0.546 * sphericalEigenvalue 6 (2 * i + 8) - 25 - 0.90) * q (2 * i + 8)) -
      16.4 * q 8 + ∑' i : ℕ, A (2 * i + 8) := by
  let P := fun i : ℕ => (0.546 * sphericalEigenvalue 6 (2 * i + 8) - 25 - 0.90) * q (2 * i + 8)
  let U := fun i : ℕ => 0.11 * sphericalEigenvalue 6 (2 * i + 8)
  have hinj : Function.Injective (fun i : ℕ => 2 * i + 8) := fun _ _ h => by simpa using h
  have sf : Summable P := by
    have h : Summable fun j => (0.546 * sphericalEigenvalue 6 j - 25 - 0.90) * q j :=
      ((he.mul_left 0.546).sub (hs.mul_left 25.90)).congr fun j => by ring
    exact h.comp_injective hinj
  have hu (i : ℕ) : 0 ≤ U i := by
    unfold U sphericalEigenvalue
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]
  have h₈ : U 0 * q 8 ≤ P 0 - 16.4 * q 8 := by
    change 0.11 * sphericalEigenvalue 6 8 * q 8 ≤
      (0.546 * sphericalEigenvalue 6 8 - 25 - 0.90) * q 8 - 16.4 * q 8
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [sphericalEigenvalue]) (hq 8)
  have hd (i : ℕ) : (U (i + 1) + U i) * q (2 * (i + 1) + 8) ≤ P (i + 1) := by
    unfold P U
    apply mul_le_mul_of_nonneg_right _ (hq _)
    unfold sphericalEigenvalue
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) i, sq_nonneg (i : ℝ)]
  have hg (i : ℕ) : -(U i * q (2 * i + 8) + U i * q (2 * (i + 1) + 8)) ≤ A (2 * i + 8) := by
    rw [show 2 * (i + 1) + 8 = 2 * i + 8 + 2 by omega]
    refine self_g_twelve_pair_ge (hq _) (hq _) (hu i) (hu i) (hp _ (by omega)) ?_
    unfold U
    exact le_of_eq (by ring)
  have h := tsum_absorb (q := fun i => q (2 * i + 8)) (u := U) (v := U)
    (f := fun i => P (i + 1)) (g := fun i => A (2 * i + 8))
    h₈ hd hg (fun i => mul_nonneg (hu i) (hq _)) ((summable_nat_add_iff 1).mpr sf)
    (hA.comp_injective hinj)
  change 0 ≤ (∑' i, P i) - 16.4 * q 8 + ∑' i : ℕ, A (2 * i + 8)
  rw [← sf.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  linarith only [h]

/-- **III.1.20, (J7).** Absorb all adjacent pairs from degree four on,
leaving `12 H + 5.39` at degree four and reserving another `.90` at every
degree from eight on. -/
theorem self_g_twelve_high_pair {q A : ℕ → ℝ} {H : ℝ} (hq : ∀ j, 0 ≤ q j)
    (hs : Summable q) (he : Summable fun j => sphericalEigenvalue 6 j * q j)
    (hA : Summable A) (hp : ∀ j : ℕ, j = 4 ∨ j = 6 ∨ 8 ≤ j →
      |A j| ≤ (if j < 8 then 12.8 else 0.22 * sphericalEigenvalue 6 j) *
        Real.sqrt (q j * q (j + 2))) (hH : 0.5166 ≤ H) :
    -(∑' i : ℕ, A (2 * i + 4)) ≤ (7.15 - 5.39) * q 4 + (42 * H + 4.4) * q 6 +
      ∑' i : ℕ, (0.546 * sphericalEigenvalue 6 (2 * i + 8) - 25 - 0.90) * q (2 * i + 8) := by
  have h₄ : -((7.15 - 5.39) * q 4 + (42 * H + 1.9) * q 6) ≤ A 4 := by
    refine self_g_twelve_pair_ge (hq 4) (hq 6) (by norm_num) (by linarith only [hH])
      (c := 12.8) (hp 4 (.inl rfl)) ?_
    linarith only [hH]
  have h₆ : -(2.5 * q 6 + 16.4 * q 8) ≤ A 6 :=
    self_g_twelve_pair_ge (hq 6) (hq 8) (by norm_num) (by norm_num) (c := 12.8)
      (hp 6 (.inr (.inl rfl))) (by norm_num)
  have htail := g_twelve_high_tail hq hs he hA fun j hj => by
    simpa only [ite_eq_right (not_lt.mpr hj)] using hp j (.inr (.inr hj))
  have hsplit : (∑' i : ℕ, A (2 * i + 4)) = A 4 + A 6 + ∑' i : ℕ, A (2 * i + 8) := by
    have h : Summable fun i : ℕ => A (2 * i + 4) :=
      hA.comp_injective (i := fun i : ℕ => 2 * i + 4) (fun _ _ h => by simpa using h)
    rw [← h.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    exact congrArg (A 4 + A 6 + ·) (tsum_congr fun i => by
      rw [show 2 * (i + 2) + 4 = 2 * i + 8 by omega])
  rw [hsplit]
  linarith only [h₄, h₆, htail]

end HarmonicMap
