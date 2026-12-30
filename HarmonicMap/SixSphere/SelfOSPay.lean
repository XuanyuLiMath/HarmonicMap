module

public import HarmonicMap.SixSphere.SelfOSRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Payment for the additional symmetric projection

III.5F.3 of `main.tex`. Compare both coefficients after clearing
the spread denominator, then use the retained part of the first mode.
-/

public section

namespace HarmonicMap

/-- The global bound (G18) pays for both terms of (5F.5) from the same reserve. -/
theorem self_os_pay {p w X Y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 ≤ w)
    (hw' : w ≤ 1) (h : p ^ 2 ≤ 1.003 * w ^ 2) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hb : 0.8 * X + (3.61 - 2.19 * w) * Y ≤ 0.0346 * (1 - 0.864 * w ^ 2)) :
    let t := min 2.45 (3.52 - 2.14 * p)
    let u := 0.17 * p ^ 2 / (1 - 0.86 * p ^ 2)
    0.8 * u * X + t * u * Y ≤ 0.34 * (6.85 / 52 * p) ^ 2 := by
  intro t u
  have dw : 0 < 1 - 0.864 * w ^ 2 := by linarith only [pow_le_pow_left₀ hw hw' 2]
  have dp : 0 < 1 - 0.86 * p ^ 2 := by linarith only [pow_le_pow_left₀ hp hp' 2]
  have h₁ : 1 - 0.864 * w ^ 2 ≤ 1 - 0.86 * p ^ 2 := by
    linarith only [h, sq_nonneg w]
  have h₂ : t * (1 - 0.864 * w ^ 2) ≤ (3.61 - 2.19 * w) * (1 - 0.86 * p ^ 2) :=
    self_os_ratio hp hp' hw hw' h
  have hc : 0.8 * X + t * Y ≤ 0.0346 * (1 - 0.86 * p ^ 2) := by
    apply le_of_mul_le_mul_right _ dw
    linarith only [mul_le_mul_of_nonneg_right h₁ hx, mul_le_mul_of_nonneg_right h₂ hy,
      mul_le_mul_of_nonneg_right hb dp.le]
  have hu : 0 ≤ u := by unfold u; positivity
  calc
    _ = u * (0.8 * X + t * Y) := by ring
    _ ≤ u * (0.0346 * (1 - 0.86 * p ^ 2)) := mul_le_mul_of_nonneg_left hc hu
    _ = 0.0346 * (0.17 * p ^ 2) := by
      unfold u
      rw [mul_left_comm, div_mul_cancel₀ _ dp.ne']
    _ ≤ _ := by linarith only [sq_nonneg p]

end HarmonicMap
