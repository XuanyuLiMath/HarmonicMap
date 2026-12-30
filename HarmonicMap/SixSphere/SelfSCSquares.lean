module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two squares in the linear strong comparison

III.5C.3 of `main.tex`. Extract the two mixed terms and the exact cost
of translating the field and its radial derivative.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The shifts in (SC3) account for both remaining linear terms in the lowering field. -/
theorem self_sc_squares (b P Y D : 𝔽) (w : ℝ) :
    26 * ‖Y + (1 / Real.sqrt 5) • P‖ ^ 2 +
      5.5 * ‖D + (45 * Real.sqrt 5 / 66 * w) • b‖ ^ 2 -
      (5.2 * ‖P‖ ^ 2 + (45 ^ 2 * 5 / 792) * w ^ 2 * ‖b‖ ^ 2) =
    26 * ‖Y‖ ^ 2 + 5.5 * ‖D‖ ^ 2 +
      Real.sqrt 5 / 6 * (62.4 * ⟪Y, P⟫ + 45 * w * ⟪D, b⟫) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hi : 1 / Real.sqrt 5 = Real.sqrt 5 / 5 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, ← sq, hs]
  rw [hi]
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
    mul_pow, div_pow, hs]
  ring

end HarmonicMap
