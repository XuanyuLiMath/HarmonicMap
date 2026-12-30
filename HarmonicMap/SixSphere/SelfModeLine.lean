module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.Sphere.LadderPolar

/-!
# The form for parallel vector coefficients

III.2C.3, `main.tex` lines 11336–11439. Keep the three elementary
pairings in the same direction to isolate the scalar coefficients.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



/-- Pairing with a multiple of the axis extracts the same multiple. -/
theorem self_mode_axis_smul (a : 𝔽) (b : Fin 6 → 𝓛) (r : ℝ) :
    selfModeAxis (r • a) b = r • selfModeAxis a b := by
  simp only [selfModeAxis, PiLp.smul_apply, smul_eq_mul, smul_sum, smul_smul]

/-- Scalar coefficients act separately on the three terms of the adjacent form. -/
theorem self_mode_line (a : 𝔽) (b c : Fin 6 → 𝓛) (w d e : ℝ) :
    selfModeInteraction (w • a) (d • a) (e • a) b c =
      w * selfModeProduct a b c + d * ⟪selfModeContract b, selfModeAxis a c⟫ +
        e * ⟪selfModeContract c, selfModeAxis a b⟫ := by
  simp only [selfModeInteraction, selfModeProduct, sphereMul_smul, self_mode_axis_smul,
    real_inner_smul_right, real_inner_smul_left, ← mul_sum]

end HarmonicMap
