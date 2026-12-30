module

public import HarmonicMap.SixSphere.SelfHighSum
import HarmonicMap.SixSphere.CoreEven
import HarmonicMap.SixSphere.ReductionRows

/-!
# Adjacent pairs before completing squares in (DE)

III.3A.1, `main.tex` lines 11818–11876. Retain the signed pairing
of degrees two and four. Bound each later pair by the geometric mean
of the two masses, with a summable eigenvalue weight on the tail.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem de_adjacent_root {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j)
    (he : Summable fun j => sphericalEigenvalue 6 j * q j) :
    Summable fun j => sphericalEigenvalue 6 j * Real.sqrt (q j * q (j + 2)) := by
  have hs := (summable_nat_add_iff 2).mpr he
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (eig6_nonneg j) (Real.sqrt_nonneg _))
    (fun j => ?_) ((he.add hs).div_const 2)
  have h : Real.sqrt (q j * q (j + 2)) ≤ (q j + q (j + 2)) / 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨div_nonneg (add_nonneg (hq j) (hq _)) (by norm_num),
      by linarith only [sq_nonneg (q j - q (j + 2))]⟩
  refine (mul_le_mul_of_nonneg_left h (eig6_nonneg j)).trans ?_
  rw [← mul_div_assoc, mul_add]
  exact div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (eig6_mono (by omega)) (hq _))) (by norm_num)

/-- The adjacent series keeps the signed first term and charges the partner
masses from degree four onwards. -/
theorem self_de_adjacent {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.754) :
    let D := sixHarmonics u x
    let a : ℝ := 0.59
    let G := 0.36 + 0.68 * (2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a))
    let L := 0.68 * a ^ 2
    let J := 18 * 0.68 * (a * (4.5 - 7.1 * a))
    let A := fun j => 9 / 22 * 0.44 * (cDegree j - 22) - 16 * G - 52.5 * L - 2 * J
    let R := fun j => Real.sqrt (D.q j * D.q (j + 2))
    Summable (fun i : ℕ => sphericalEigenvalue 6 (2 * i + 8) * R (2 * i + 8)) ∧
      A 2 * D.N 2 - 12.51 * R 4 - 10 * R 6 -
        0.18 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 8) * R (2 * i + 8)) ≤
      ∑' i : ℕ, A (2 * i + 2) * D.N (2 * i + 2) := by
  intro D a G L J A R
  obtain ⟨hq, he⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  have hR : Summable (fun i : ℕ => sphericalEigenvalue 6 (2 * i + 8) * R (2 * i + 8)) :=
    (de_adjacent_root hq he).comp_injective (i := fun i : ℕ => 2 * i + 8)
      (fun _ _ h => by simpa using h)
  refine ⟨hR, ?_⟩
  have hA : Summable (fun i : ℕ => A (2 * i + 2) * D.N (2 * i + 2)) := by
    simpa only [A, mul_zero, add_zero] using self_adjacent_summable hu hharm hF hs G L J 0
  have hb (j : ℕ) (hj : 2 ≤ j) {b : ℝ} (hc : |A j| * 0.4385 ≤ b) :
      -(b * R j) ≤ A j * D.N j := by
    apply neg_le.mp
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    have hn : |D.N j| ≤ 0.4385 * R j := ((degree_coupling hu hF hs ht).1 j hj).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hX]) (Real.sqrt_nonneg _))
    exact (mul_le_mul_of_nonneg_left hn (abs_nonneg _)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))
  have h₄ := hb 4 (by decide) (b := 12.51) (by norm_num [A, G, L, J, a, cDegree])
  have h₆ := hb 6 (by decide) (b := 10) (by norm_num [A, G, L, J, a, cDegree])
  have high (j : ℕ) (hj : 8 ≤ j) : |A j| * 0.4385 ≤ 0.18 * sphericalEigenvalue 6 j := by
    have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 0.4385), ← abs_mul, abs_le]
    simp only [A, G, L, J, a, cDegree, sphericalEigenvalue]
    push_cast
    constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
  have htail (i : ℕ) : -0.18 * (sphericalEigenvalue 6 (2 * i + 8) * R (2 * i + 8)) ≤
      A (2 * (i + 3) + 2) * D.N (2 * (i + 3) + 2) := by
    rw [show 2 * (i + 3) + 2 = 2 * i + 8 by omega, neg_mul, ← mul_assoc]
    exact hb _ (by omega) (high _ (by omega))
  have low := (hR.mul_left (-0.18)).tsum_le_tsum htail ((summable_nat_add_iff 3).mpr hA)
  rw [tsum_mul_left] at low
  rw [← hA.sum_add_tsum_nat_add 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  linarith only [h₄, h₆, low]

end HarmonicMap
