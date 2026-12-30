module

public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.ReductionRows

/-!
# The even tail in (DE)

III.3A.1, `main.tex` lines 11822–11834 and 11891–11902. The arithmetic
mean bounds each adjacent pairing. Shifting the second half of the sum
leaves half of the degree-eight weight available for the preceding pair.
-/

public section

namespace HarmonicMap

/-- The diagonal tail pays for all its adjacent terms and at least `5 n₈`. -/
theorem self_de_tail {n : ℕ → ℝ} (hn : ∀ i, 0 ≤ n i)
    (hs : Summable fun j => sphericalEigenvalue 6 j * n j) :
    5 * n 8 + 0.18 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) *
      Real.sqrt (n (2 * i + 8) * n (2 * i + 8 + 2))) ≤
      ∑' i : ℕ, (0.92 * sphericalEigenvalue 6 (2 * i + 8) - 33) * n (2 * i + 8) := by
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
  rw [show E 0 = 104 * n 8 by norm_num [E, sphericalEigenvalue]] at h₀
  have heig (i : ℕ) : 104 ≤ sphericalEigenvalue 6 (2 * i + 8) :=
    le_trans (by norm_num [sphericalEigenvalue]) (eig6_mono (i := 8) (by omega))
  have sd := summable_even_mul (c := fun j => 0.92 * sphericalEigenvalue 6 j - 33)
    (n := 8) (M := 1) hn hs (fun i => by rw [abs_le]; constructor <;> linarith only [heig i])
  refine le_trans ?_ ((se.mul_left 0.18).tsum_le_tsum (fun i => ?_) sd)
  · rw [tsum_mul_left]
    change 5 * n 8 + 0.18 * (∑' i, R i) ≤ 0.18 * ∑' i, E i
    linarith only [hsum, h₀, hn 8]
  · dsimp only [E]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [heig i]) (hn _)

end HarmonicMap
