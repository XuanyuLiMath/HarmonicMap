module

public import HarmonicMap.Defs.SelfNN
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Error terms in the trace projection

III.7B.6 of `main.tex`. Use the operator estimate only after the
two mixed coefficients have been added.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- Transfer signed product bounds to the error in (FI14). -/
theorem self_nn_error {X V B Z W p c d e f : ℝ}
    (hp : 0 ≤ p) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hb : |B| ≤ 0.1203 * p * X ^ 2) (hz : |Z| ≤ 0.1203 * p * X * V)
    (hw : |W| ≤ 0.1203 * p * V ^ 2)
    {A R S T : ℝ} (ha : |A| ≤ e) (hr : 0.1203 * |R| ≤ c)
    (hs : 0.1203 * |S| ≤ d) (ht : 0.1203 * |T| ≤ f) :
    |A * V ^ 2 + R * B + S * Z + T * W| ≤
      p * (c * X ^ 2 + d * X * V) + (e + f * p) * V ^ 2 := by
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
  simp only [abs_mul, abs_of_nonneg (sq_nonneg V)]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg V),
    mul_le_mul_of_nonneg_left hb (abs_nonneg R),
    mul_le_mul_of_nonneg_left hz (abs_nonneg S),
    mul_le_mul_of_nonneg_left hw (abs_nonneg T),
    mul_le_mul_of_nonneg_right hr (mul_nonneg hp (sq_nonneg X)),
    mul_le_mul_of_nonneg_right hs (mul_nonneg hp (mul_nonneg hx hv)),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hp (sq_nonneg V))]

end HarmonicMap
