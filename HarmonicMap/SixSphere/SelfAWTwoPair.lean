module

public import HarmonicMap.SixSphere.SelfAWTwoParity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Separating the two height parities in (AW2)

III.4C.3 of `main.tex`. Use the normalized first and third
angular coordinates. Only the even part of the first one
has its constant matrix removed.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The interaction at two heights, in the normalized angular coordinates. -/
theorem self_aw_two_pair (V V' L L' D D' θ : E) (c d a e r k y y' : ℝ) :
    let U := (1 / 2 : ℝ) • (V + V')
    let W := (1 / 2 : ℝ) • (V - V')
    let S := (1 / 2 : ℝ) • (L - L')
    let R := (1 / 2 : ℝ) • (L + L') - (k / 54) • θ
    let Q := (1 / 2 : ℝ) • (D + D')
    let T := (1 / 2 : ℝ) • (D - D')
    let f := (y + y') / 2
    let o := (y - y') / 2
    let P := fun (s t : ℝ) (B X Z : E) => 2 * r *
      ((c - s * a) * ⟪(1 / 2 : ℝ) • X, B⟫ + (d - s * e) * ⟪(Real.sqrt 3 / 2) • Z, B⟫ +
       k * t * ⟪θ, B⟫)
    (P 1 y V L D + P (-1) y' V' L' D') / 2 =
      r * (⟪S, c • W - a • U⟫ + ⟪R, c • U - a • W⟫) +
        Real.sqrt 3 * r * (⟪Q, d • U - e • W⟫ + ⟪T, d • W - e • U⟫) +
        2 * r * k * ((f + c / 108) * ⟪θ, U⟫ + (o - a / 108) * ⟪θ, W⟫) := by
  intro U W S R Q T f o P
  have hv : U + (1 : ℝ) • W = V := by unfold U W; module
  have hw : U + (-1 : ℝ) • W = V' := by unfold U W; module
  have hl : (1 / 2 : ℝ) • ((1 : ℝ) • S + R) + (k / 108) • θ = (1 / 2 : ℝ) • L := by
    unfold S R
    module
  have hm : (1 / 2 : ℝ) • ((-1 : ℝ) • S + R) + (k / 108) • θ = (1 / 2 : ℝ) • L' := by
    unfold S R
    module
  have hd : Q + (1 : ℝ) • T = D := by unfold Q T; module
  have he : Q + (-1 : ℝ) • T = D' := by unfold Q T; module
  have hy : f + 1 * o = y := by unfold f o; ring
  have hz : f + (-1) * o = y' := by unfold f o; ring
  have h := self_aw_two_parity U W S R Q T θ c d a e r k f o
  dsimp only at h
  rw [hl, hm, hv, hw, hd, he, hy, hz] at h
  exact h

end HarmonicMap
