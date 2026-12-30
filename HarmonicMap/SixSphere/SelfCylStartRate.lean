module

public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The initial round degrees of the weak coordinate

III.4E.3 and III.4F.3–4, `main.tex` lines 15336–15350 and 15936–15948.
At round degrees two and three the angular degree-two costs use eigenvalues
14 and 24. The remaining even and higher odd tails start at 36 and 84.
-/

public section

namespace HarmonicMap

/-- The angular degree-two contribution at round degree two costs at most 1.644 times t. -/
theorem self_cyl_start_even {a t s x₀ x₁ x₂ : ℝ}
    (ht : 0 ≤ t) (hst : s ≤ 0.60 * t) (h₂ : 0 ≤ x₂) :
    36 * s * x₀ + (8.88 * a + 32.35 * s) * x₁ +
      s * (sphericalEigenvalue 6 2 - 11.26) * x₂ ≤
      36 * s * x₀ + 32.35 * s * x₁ + 8.88 * a * x₁ + 1.644 * t * x₂ := by
  rw [show sphericalEigenvalue 6 2 = 14 by norm_num [sphericalEigenvalue]]
  rw [add_mul, add_comm (8.88 * a * x₁), ← add_assoc]
  exact add_le_add le_rfl (mul_le_mul (by linarith only [hst]) le_rfl h₂
    (mul_nonneg (by norm_num) ht))

/-- At round degree three the angular degree-three cost fits within the unweighted part. -/
theorem self_cyl_start_odd {t s x₁ x₂ x₃ : ℝ}
    (ht : 0 ≤ t) (hst : s ≤ 0.60 * t) (h₃ : 0 ≤ x₃) :
    (12 * t + 5.25 * s) * x₁ + s * (2 / 3 * sphericalEigenvalue 6 3 - 6) * x₂ +
      14 * s * x₃ ≤ 12 * t * (x₁ + x₃) + 10 * s * x₂ + 5.25 * s * x₁ := by
  rw [show sphericalEigenvalue 6 3 = 24 by norm_num [sphericalEigenvalue]]
  linarith only [mul_le_mul_of_nonneg_right hst h₃, mul_nonneg ht h₃]

/-- Lower eigenvalue bound for the even tail. -/
theorem self_cyl_lambda_even (i : ℕ) : 36 ≤ sphericalEigenvalue 6 (2 * i + 4) :=
  le_trans (by norm_num [sphericalEigenvalue]) (eig6_mono (i := 4) (by omega))

/-- Lower eigenvalue bound for the odd tail beyond degree five. -/
theorem self_cyl_lambda_odd (i : ℕ) : 84 ≤ sphericalEigenvalue 6 (2 * i + 7) :=
  le_trans (by norm_num [sphericalEigenvalue]) (eig6_mono (i := 7) (by omega))

end HarmonicMap
