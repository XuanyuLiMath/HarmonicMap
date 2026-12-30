module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

/-!
# Expansion of the four parity squares

III.4F.3, (WH10) of `main.tex` lines 15798–15865. Collect the
contributions of the two strong degrees to the even and odd
diagonals and the common mixed coefficient.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The four square costs and the original pairing give the stated symmetric form. -/
theorem self_wh_ten_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v w t A B P Q z C D : ℝ) (E O : H) :
    let X := P • O - (z * A) • E
    let Y := P • E - (z * A) • O
    let Z := Q • O - (z * B) • E
    let T := Q • E - (z * B) • O
    let a := D + (v * P ^ 2 + t * Q ^ 2) + z ^ 2 * (u * A ^ 2 + w * B ^ 2)
    let b := D + (u * P ^ 2 + w * Q ^ 2) + z ^ 2 * (v * A ^ 2 + t * B ^ 2)
    let L := C + (u + v) * A * P + (w + t) * B * Q
    D * (‖E‖ ^ 2 + ‖O‖ ^ 2) - 2 * z * C * ⟪E, O⟫ +
        (u * ‖X‖ ^ 2 + v * ‖Y‖ ^ 2 + w * ‖Z‖ ^ 2 + t * ‖T‖ ^ 2) =
      a * ‖E‖ ^ 2 + b * ‖O‖ ^ 2 - 2 * z * L * ⟪E, O⟫ := by
  dsimp only
  simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm O E, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end HarmonicMap
