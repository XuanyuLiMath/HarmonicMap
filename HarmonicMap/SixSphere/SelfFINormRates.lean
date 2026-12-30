module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Squared norm bound for the trace-free cubic coefficient

III.3D.1, `main.tex` lines 12960–12978, (FI3). Keep the signed
term 8.4η and bound only the error in its coefficient by absolute value.
-/

public section

namespace HarmonicMap

/-- Combining the residual norm and pairing estimates gives the second bound in (FI3). -/
theorem self_fi_norm_rates {J m η : ℝ} (hj : 14.9 < J) (hj' : J < 15.51)
    (hm : 0 ≤ m) (hm' : m ≤ 0.243) (hη : |η| ≤ 0.48) :
    7 * (64 / 6237) * (J ^ 2 + 2 * J * (3.86 * η + (1.47 * m + 0.053)) +
      (9.1 * m + 0.053) ^ 2) ≤ 18.8 + 8.4 * η := by
  have h₀ : 0 ≤ J := by linarith only [hj]
  have hn : 7 * (64 / 6237) * (J ^ 2 + 2 * J * (1.47 * m + 0.053) +
      (9.1 * m + 0.053) ^ 2) < 18.57 := by
    linarith only [hj', hm', pow_le_pow_left₀ h₀ hj'.le 2, pow_le_pow_left₀ hm hm' 2,
      mul_le_mul hj'.le hm' hm (by norm_num)]
  let c := 7 * (64 / 6237) * (2 * J) * 3.86 - 8.4
  have hc : |c| ≤ 0.21 := by
    unfold c
    rw [abs_le]
    constructor <;> linarith only [hj, hj']
  have he : c * η ≤ 0.21 * 0.48 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hc hη (abs_nonneg _) (by norm_num)
  unfold c at he
  linarith only [hn, he]

end HarmonicMap
