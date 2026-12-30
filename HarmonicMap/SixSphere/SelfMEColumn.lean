module

public import HarmonicMap.SixSphere.SelfLEColumns
import Mathlib.Tactic.Ring

/-!
# Removing a fraction of the projected source

III.6B.4 of `main.tex`, (6B.6). Scale the test by the chosen fraction
and divide the energy coefficient by the column weight.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- Cost of removing a fraction of one projected column in (6B.6). -/
theorem self_me_column (b v p q F : 𝔽) (θ : ℝ) {A B C w : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 < C) (hw : 0 < w)
    (hp : ‖p‖ ^ 2 ≤ A * ‖b‖ ^ 2) (hq : ‖q‖ ^ 2 ≤ B * ‖v‖ ^ 2) :
    -(20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) / (4 * C) * (w * (A / 20 + B / 280)) ≤
      C * (θ ^ 2 / w) * ‖F‖ ^ 2 + θ * ⟪p + q, F⟫ := by
  have h := self_le_columns b v p q (θ • F) ha hb (div_pos hc hw) hp hq
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    ← mul_div_assoc, div_div_eq_mul_div] at h
  convert h using 1 <;> ring

end HarmonicMap
