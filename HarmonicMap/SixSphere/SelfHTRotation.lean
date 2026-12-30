module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Rotation gain for the second angular mode

III.5B.1 of `main.tex`. Use the common lower factor s in the
contraction and the rotation gain. Completing a constant square
then gives the raising estimate, including at s = 0.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem ht_rotation_square (Z L : E) :
    14.1 * ‖Z‖ ^ 2 ≤
      26.775 * ‖Real.sqrt 0.7 • Z - Real.sqrt 0.3 • L‖ ^ 2 + 24.48 * ‖L‖ ^ 2 := by
  have h := sq_nonneg ‖(26.775 * Real.sqrt 0.7 * Real.sqrt 0.3) • Z - (32.5125 : ℝ) • L‖
  simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.7),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.3)] at h ⊢
  linarith only [h, sq_nonneg ‖Z‖]

/-- The radial bounds and the raising and tangential estimates on degree two. -/
theorem self_ht_rotation (Z L : E) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    let x := 1 - s
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    26.775 * s ≤ V₀ ∧ V₀ ≤ 26.775 ∧ 24.48 ≤ 12 * lam ∧
      14.1 * s * ‖Z‖ ^ 2 ≤ V₀ * ‖Real.sqrt 0.7 • Z - Real.sqrt 0.3 • L‖ ^ 2 +
        12 * lam * ‖L‖ ^ 2 ∧
      14.1 * s + 6.12 + 12.67 * s ≤ 3 * lam + V₀ := by
  intro x k lam V₀
  have hx : 0 ≤ 1 - s := sub_nonneg.mpr hs'
  have hv : 26.775 * s ≤ V₀ := by
    unfold V₀
    linarith only [mul_nonneg hs hx, mul_nonneg (sq_nonneg s) hx]
  have hv' : V₀ ≤ 26.775 := by
    unfold V₀
    linarith only [hx, sq_nonneg (1 - s), mul_nonneg hs (sq_nonneg (1 - s))]
  have hl : 24.48 ≤ 12 * lam := by
    unfold lam k x
    linarith only [hx, sq_nonneg (1 - s)]
  refine ⟨hv, hv', hl, ?_, ?_⟩
  · have hl' : 24.48 * s ≤ 12 * lam := by linarith only [hs', hl]
    linarith only [mul_le_mul_of_nonneg_left (ht_rotation_square Z L) hs,
      mul_le_mul_of_nonneg_right hv (sq_nonneg ‖Real.sqrt 0.7 • Z - Real.sqrt 0.3 • L‖),
      mul_le_mul_of_nonneg_right hl' (sq_nonneg ‖L‖)]
  · linarith only [hs, hv, hl]

end HarmonicMap
