module

public import HarmonicMap.Defs.Harmonics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eigenvalue coefficients for adjacent degrees

III.3E.5, `main.tex` lines 13373–13394. Interchanging the two
degrees reverses the signed gap and preserves the scalar coefficient
in the pairing of (M.9).
-/

public section

namespace HarmonicMap

/-- The skew and scalar coefficients of (M.9) for either order of the adjacent degrees. -/
theorem self_moment_nine_gap {i j k : ℕ}
    (hij : i = k ∧ j = k + 1 ∨ i = k + 1 ∧ j = k) (hk : 2 ≤ k) :
    let g := sphericalEigenvalue 6 i - sphericalEigenvalue 6 j
    let a := (sphericalEigenvalue 6 i + sphericalEigenvalue 6 j - 20) / 2
    64 ≤ g ^ 2 ∧ |g| = 2 * (k : ℝ) + 6 ∧ |a| = ((k : ℝ) - 1) * ((k : ℝ) + 7) := by
  intro g a
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : sphericalEigenvalue 6 (k + 1) - sphericalEigenvalue 6 k = 2 * (k : ℝ) + 6 := by
    unfold sphericalEigenvalue
    push_cast
    ring
  have hg : |g| = 2 * (k : ℝ) + 6 := by
    unfold g
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rw [hi, hj, abs_sub_comm, hd, abs_of_nonneg (by linarith only [hk'])]
    · rw [hi, hj, hd, abs_of_nonneg (by linarith only [hk'])]
  have ha : a = ((k : ℝ) - 1) * ((k : ℝ) + 7) := by
    unfold a sphericalEigenvalue
    rcases hij with ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> rw [hi, hj] <;> push_cast <;> ring
  refine ⟨?_, hg, ?_⟩
  · rw [← sq_abs, hg]
    linarith only [hk', sq_nonneg (k : ℝ)]
  · rw [ha, abs_of_nonneg (mul_nonneg (by linarith only [hk']) (by linarith only [hk']))]

end HarmonicMap
