module

public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# High-degree charges in the moment comparison

III.3E.5, `main.tex` lines 13394–13414. Above degree six the
two neighboring charges fit inside the odd energy budget. At six
one charge leaves 41.71 for the two successive square completions.
-/

public section

namespace HarmonicMap

/-- The energy above degree six covers both adjacent charges from (M.9). -/
theorem self_moment_nine_energy (k : ℕ) (hk : 7 ≤ k) :
    (sphericalEigenvalue 6 (k - 1) + sphericalEigenvalue 6 k) / 8 ≤
      0.60 * sphericalEigenvalue 6 k := by
  have hl := (eig6_nonneg 7).trans (eig6_mono hk)
  linarith only [hl, eig6_mono (Nat.sub_le k 1)]

/-- The remaining degree-six coefficient after the charge for the pair (6,7). -/
theorem self_moment_nine_six :
    41.71 + sphericalEigenvalue 6 6 / 8 ≤ 0.757 * sphericalEigenvalue 6 6 := by
  norm_num [sphericalEigenvalue]

/-- Completing the squares at six and five leaves the coefficient K₄ at degree four. -/
theorem self_moment_nine_high (X Y Z m : ℝ) :
    (16.1 + 6 * m) * X ^ 2 ≤ (17.5 + 6 * m) * X ^ 2 + 18.8 * Y ^ 2 + 41.71 * Z ^ 2 -
      9.89 * X * Y - 11.69 * Y * Z := by
  have h₅ : 17.9 * Y ^ 2 ≤ 18.8 * Y ^ 2 + 41.71 * Z ^ 2 - 11.69 * Y * Z := by
    linarith only [sq_nonneg (83.42 * Z - 11.69 * Y), sq_nonneg Y]
  linarith only [h₅, sq_nonneg (35.8 * Y - 9.89 * X), sq_nonneg X]

end HarmonicMap
