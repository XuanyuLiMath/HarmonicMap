module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Weak coefficient of the constant term

III.3D.2, `main.tex` lines 13028–13058, (FI26). After clearing
the denominator, use the fixed cap on m in the cubic term and the
bound proportional to p in the lower powers.
-/

public section

namespace HarmonicMap

/-- The coefficient of the weak linear mass satisfies both branches of the minimum. -/
theorem self_fi_twenty_six_weak {m p : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hp : 0 ≤ p) (hmp : m ≤ 0.325 * p) :
    (0.0386 + 1.01 * m ^ 2) / (1 - m) ≤ min 0.130 (0.039 + 0.017 * p + 0.153 * p ^ 2) := by
  have hd : 0 < 1 - m := by linarith only [hm']
  apply le_min
  · rw [div_le_iff₀ hd]
    linarith only [hm', pow_le_pow_left₀ hm hm' 2]
  · rw [div_le_iff₀ hd]
    linarith only [hp, hmp, pow_le_pow_left₀ hm hmp 2, sq_nonneg p,
      mul_le_mul_of_nonneg_left hmp hp, mul_le_mul_of_nonneg_left hm' (sq_nonneg p)]

end HarmonicMap
