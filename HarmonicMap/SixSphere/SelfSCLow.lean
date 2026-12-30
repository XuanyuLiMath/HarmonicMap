module

public import HarmonicMap.SixSphere.SelfSCBalance
public import HarmonicMap.Defs.SelfRadialPair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Low terms of the strong current in vector notation

III.5C.3 of `main.tex`. The affine test pairs with the first two moments.
Restore the current and the exact cost of the two squares.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem sc_cross (b v : 𝔽) :
    |⟪b, v⟫| ≤ 0.125 * ‖b‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  refine (abs_real_inner_le_norm b v).trans ?_
  linarith only [sq_nonneg (‖b‖ - 4 * ‖v‖)]

/-- The affine and current pairings dominate the last three coefficients in (SC3). -/
theorem self_sc_low (b m : 𝔽) :
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let M := 75 * Real.pi / 256
    let Q := 6 / 7 * ‖m‖ ^ 2 - 1 / 7 * ⟪m, b⟫ + 5 / 56 * ‖b‖ ^ 2
    let K := 5.2 * (0.2275 * ‖b‖ ^ 2 - 0.4 * ⟪b, v⟫ + ‖v‖ ^ 2) +
      (45 ^ 2 * 5 / 792) * (1 / 7 - 1.6 / 21 + 0.64 * 5 / 231) * ‖b‖ ^ 2
    let S := (-75 * 1.69 - 2 * (8.67 + 1.02 / 7)) * ⟪m, j⟫ - 2.04 / 14 * ⟪b, j⟫
    let W := ⟪(214 : ℝ) • b + (15 : ℝ) • v, m⟫ -
      ⟪(178 : ℝ) • b + (251 : ℝ) • v, (6 / 7 : ℝ) • m - (1 / 14 : ℝ) • b⟫
    let R := selfSCBB M * ‖b‖ ^ 2 + 2 * selfSCBV M * ⟪b, v⟫ + selfSCVV M * ‖v‖ ^ 2
    4.138 * ‖b‖ ^ 2 + 140.147 * ‖v‖ ^ 2 - 0.722 * ⟪b, v⟫ - 0.065 * ‖j‖ ^ 2 ≤
      (-90.7 * ‖m‖ ^ 2 + 7.1 * ⟪m, b⟫ - 3.36 * ‖b‖ ^ 2) + 0.011 * ‖b‖ ^ 2 + 0.65 * ‖v‖ ^ 2 +
      (-0.26 + 45.53 / 7 - 7.1) * ⟪b, v⟫ + S - 9.14 * ‖j‖ ^ 2 - 6 * Q - K + W - R / 24 := by
  intro v j M Q K S W R
  have h := self_sc_balance (sq_nonneg ‖b‖) (sq_nonneg ‖v‖) (sc_cross b v)
  have hm : m = v - (0.2 : ℝ) • b := (add_sub_cancel_right m _).symm
  unfold Q K S W R M j
  rw [hm]
  simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, inner_sub_left, inner_sub_right,
    inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm b v]
  dsimp only at h
  linarith only [h]

end HarmonicMap
