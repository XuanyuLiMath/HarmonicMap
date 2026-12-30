module

public import HarmonicMap.SixSphere.SelfNNClose
import Mathlib.Tactic.Linarith

/-!
# The absolute seventh trace projection

III.7B.6 of `main.tex`. Use both mixed orders before charging
the symmetric term against the operator bound.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The absolute version used for the first row of the tail estimate after (FI14). -/
theorem self_nn_seven_close
    {x y z X V Y B Z W p : ℝ} {r s u₁ u₂ v₁ v₂ : 𝓡}
    (hp : 0 ≤ p) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hb : |B| ≤ 0.1203 * p * X ^ 2) (hz : |Z| ≤ 0.1203 * p * X * V)
    (hw : |W| ≤ 0.1203 * p * V ^ 2)
    (hp' : p ≤ 1) (hY : |Y| ≤ X * V)
    (ha : |0.84 * x + selfNNProduct r u₁| ≤ 1.82)
    (hy : |0.84 * y + selfNNProduct r u₂ + selfNNProduct s u₁| ≤ 2.4)
    (he : |0.84 * z + selfNNProduct s u₂| ≤ 0.8)
    (hc : 0.1203 * |selfNNProduct r v₁| ≤ 0.38)
    (hd : 0.1203 * |selfNNProduct r v₂ + selfNNProduct s v₁| ≤ 1.3)
    (hf : 0.1203 * |selfNNProduct s v₂| ≤ 0.7) :
    |selfNNMode x y z r s u₁ u₂ v₁ v₂ X V Y B Z W| ≤
      2.2 * X ^ 2 + 3.7 * X * V + 1.5 * V ^ 2 := by
  obtain ⟨a, b, E, ha', hb', heq, hE⟩ :=
    self_nn_close hp hx hv hb hz hw (abs_le.mp ha) (abs_le.mp hy) he hc hd hf
  rw [heq]
  have h₁ := mul_le_mul (abs_le.mpr hb') hY (abs_nonneg Y) (by norm_num : (0 : ℝ) ≤ 2.4)
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mpr ha') (sq_nonneg X)
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) hE).trans ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg X), abs_mul]
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_right hp' (sq_nonneg X),
    mul_le_mul_of_nonneg_right hp' (sq_nonneg V),
    mul_le_mul_of_nonneg_right hp' (mul_nonneg hx hv)]

end HarmonicMap
