module

public import HarmonicMap.Defs.SixSphereComparison
import HarmonicMap.SixSphere.SelfRotationCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Adjacent even-degree coefficients in (J10)

III.1.23, `main.tex` lines 9667–9691. Combine the two spectral
multipliers and the rotation bound (NE1). The first two pairs have a
common numerical bound. From degree eight on, all three contributions
are controlled by the eigenvalue of the lower degree.
-/

public section

namespace HarmonicMap

private theorem g_fifteen_adjacent_low {j : ℕ} {c : ℝ} (hj : j = 4 ∨ j = 6)
    (hc : c ≤ 0.138) :
    |0.18 * (cDegree j - 22) - 21.182886| * 0.4385 +
      0.228 * (9 / 22) * 0.30 * (cDegree j - 22) +
      0.893 * Real.sqrt (c * (sphericalEigenvalue 6 (j + 2) - 24)) ≤ 10.8 := by
  rw [add_comm, ← le_sub_iff_add_le, mul_comm 0.893, ← le_div_iff₀ (by norm_num),
    Real.sqrt_le_iff]
  rcases hj with rfl | rfl <;> norm_num [cDegree, sphericalEigenvalue] <;> linarith only [hc]

private theorem g_fifteen_adjacent_high {j : ℕ} {c : ℝ} (hj : 8 ≤ j) (hc : c ≤ 0.216) :
    |0.18 * (cDegree j - 22) - 21.182886| * 0.4385 +
      0.228 * (9 / 22) * 0.30 * (cDegree j - 22) +
      0.893 * Real.sqrt (c * (sphericalEigenvalue 6 (j + 2) - 24)) ≤
      0.22 * sphericalEigenvalue 6 j := by
  have hj' : (8 : ℝ) ≤ j := by exact_mod_cast hj
  have he : 104 ≤ sphericalEigenvalue 6 j := by
    unfold sphericalEigenvalue
    push_cast
    linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
  have hd : cDegree j - 22 ≤ 1.04 * sphericalEigenvalue 6 j := by
    unfold cDegree sphericalEigenvalue
    push_cast
    linarith only [sq_nonneg ((j : ℝ) - 22.5)]
  have ha : |0.18 * (cDegree j - 22) - 21.182886| ≤ 0.18 * 1.04 * sphericalEigenvalue 6 j := by
    rw [abs_le]
    constructor
    · unfold cDegree
      linarith only [he, hj', sq_nonneg ((j : ℝ) - 8)]
    · linarith only [hd]
  have hr : 0 ≤ sphericalEigenvalue 6 (j + 2) - 24 ∧
      sphericalEigenvalue 6 (j + 2) - 24 ≤ 1.22 * sphericalEigenvalue 6 j := by
    unfold sphericalEigenvalue
    push_cast
    constructor <;> linarith only [hj', sq_nonneg ((j : ℝ) - 8)]
  have hs : Real.sqrt (c * (sphericalEigenvalue 6 (j + 2) - 24)) ≤
      0.051 * sphericalEigenvalue 6 j := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith only [he], ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hc hr.1, hr.2, he,
      sq_nonneg (sphericalEigenvalue 6 j - 104)]
  linarith only [ha, hd, hs, he]

/-- The full cost per adjacent pair starting at degree four or six,
and the uniform bound starting at any degree at least eight. -/
theorem self_g_fifteen_adjacent {j : ℕ} (hj : j = 4 ∨ j = 6 ∨ 8 ≤ j) :
    let c := 36 / 65 * (7 / 18) * ((2 * (j : ℝ) + 7) * (j + 2) * (j + 1) /
      ((2 * j + 9) * (j - 1) * (j + 10)))
    |0.18 * (cDegree j - 22) - 21.182886| * 0.4385 +
      0.228 * (9 / 22) * 0.30 * (cDegree j - 22) +
      0.893 * Real.sqrt (c * (sphericalEigenvalue 6 (j + 2) - 24)) ≤
      if j < 8 then 10.8 else 0.22 * sphericalEigenvalue 6 j := by
  intro c
  have hj₀ : 3 ≤ j := by omega
  have hc := self_rotation_coeff (by exact_mod_cast hj₀ : (3 : ℝ) ≤ j)
  split
  · have h : j = 4 ∨ j = 6 := by omega
    exact g_fifteen_adjacent_low h (hc.2.1 (by exact_mod_cast h))
  · have h : 8 ≤ j := by omega
    exact g_fifteen_adjacent_high h (hc.2.2 (by exact_mod_cast h))

end HarmonicMap
