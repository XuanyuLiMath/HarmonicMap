module

public import HarmonicMap.Defs.SelfRadialPair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Absorbing the mixed current

III.5C.3 of `main.tex`. Use 24 units of the weighted projection error
against the part of (AK0) remaining on the lowering quadratic.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem sc_multiplier {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    0 ≤ Real.sqrt 5 / 3 * V ∧ Real.sqrt 5 / 3 * V ≤ 22.5 * s := by
  intro V
  have h₁ := mul_le_mul_of_nonneg_left hs' hs
  have h₂ := mul_le_mul_of_nonneg_left hs' (sq_nonneg s)
  have h₃ : 0 ≤ V := by unfold V; linarith only [h₁, h₂, hs]
  have h₄ : V ≤ 30.154 * s := by
    unfold V
    linarith only [hs, sq_nonneg s, pow_nonneg hs 3]
  have hr : Real.sqrt 5 ≤ 2.237 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hp : 0 ≤ Real.sqrt 5 / 3 := by positivity
  refine ⟨mul_nonneg hp h₃, ?_⟩
  exact (mul_le_mul_of_nonneg_left h₄ hp).trans (by
    linarith only [hs, mul_le_mul_of_nonneg_right hr hs])

/-- The estimate on the remaining part of the mixed term, including s = 0. -/
theorem self_sc_absorb {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (A Y : 𝔽) :
    let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    Real.sqrt 5 / 3 * V * ⟪A, Y⟫ ≤ 24 * (s * ‖A‖ ^ 2) + 5.28 * s * ‖Y‖ ^ 2 := by
  intro V
  obtain ⟨h₁, h₂⟩ := sc_multiplier hs hs'
  refine (mul_le_mul_of_nonneg_left (real_inner_le_norm A Y) h₁).trans ?_
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ ‖A‖ * ‖Y‖)).trans ?_
  linarith only [mul_nonneg hs (sq_nonneg (32 * ‖A‖ - 15 * ‖Y‖)),
    mul_nonneg hs (sq_nonneg ‖Y‖)]

/-- Completing the square in F gives the cost of any affine test W. -/
theorem self_sc_test {s : ℝ} (hs : 0 < s) (F H W : 𝔽) :
    ⟪F, W⟫ - ‖H - W‖ ^ 2 / s / 24 ≤ 6 * (s * ‖F‖ ^ 2) + ⟪F, H⟫ := by
  have h := sq_nonneg ‖(12 * s) • F + (H - W)‖
  rw [norm_add_sq_real, real_inner_smul_left, inner_sub_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at h
  apply le_of_sub_nonneg
  refine nonneg_of_mul_nonneg_left ?_ hs
  rw [show (6 * (s * ‖F‖ ^ 2) + ⟪F, H⟫ - (⟪F, W⟫ - ‖H - W‖ ^ 2 / s / 24)) * s =
      6 * s ^ 2 * ‖F‖ ^ 2 + s * (⟪F, H⟫ - ⟪F, W⟫) + ‖H - W‖ ^ 2 / 24 by
        field_simp
        ring]
  linarith only [h]

end HarmonicMap
