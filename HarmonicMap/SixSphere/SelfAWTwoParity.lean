module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Height reflection at angular degree two

III.4C.3, (4C.3)–(4C.4) and (AW2) in `main.tex`. Averaging over
the two heights combines the θ component of the first mode with
the weak average. The fields S and T change sign, while R and Q
are even in the height.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The two signed interactions give the four angular pairings and two θ sources. -/
theorem self_aw_two_parity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U W S R Q T θ : E) (c d a e r k f o : ℝ) :
    let P := fun s : ℝ => 2 * r *
      ((c - s * a) * ⟪(1 / 2 : ℝ) • (s • S + R) + (k / 108) • θ, U + s • W⟫ +
        (d - s * e) * ⟪(Real.sqrt 3 / 2) • (Q + s • T), U + s • W⟫ +
        k * (f + s * o) * ⟪θ, U + s • W⟫)
    (P 1 + P (-1)) / 2 =
      r * (⟪S, c • W - a • U⟫ + ⟪R, c • U - a • W⟫) +
        Real.sqrt 3 * r * (⟪Q, d • U - e • W⟫ + ⟪T, d • W - e • U⟫) +
        2 * r * k * ((f + c / 108) * ⟪θ, U⟫ + (o - a / 108) * ⟪θ, W⟫) := by
  intro P
  simp only [P, inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right]
  ring

end HarmonicMap
