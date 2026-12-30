module

public import HarmonicMap.SixSphere.SelfOCFiveOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dual matrix estimate for the even first mode

III.6B.1 of `main.tex`, (EV1). Testing against the output vector retains
the directional component shared between the trace and the two matrix rows.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem le_matrix_row (A : ℝ) {w X H Y : ℝ} (hw : 0 < w)
    (hh : 0 ≤ H) (hy : 0 ≤ Y) (hx : X ^ 2 ≤ Y * H) :
    2 * A * X ≤ w * H * A ^ 2 + Y / w := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hx (sq_nonneg (2 * A))).trans ?_
  have he : (2 * A) ^ 2 * (Y * H) = 4 * (w * H * A ^ 2) * (Y / w) := by
    field_simp
    ring
  rw [he]
  linarith only [sq_nonneg (w * H * A ^ 2 - Y / w)]

private theorem le_matrix_dual (P c w : ℝ) (hw : 1 < w) :
    let u := w / (w - 1)
    let v := 5 * u / (5 * u - 3)
    0 < u ∧ 0 < v ∧ c / w + (6 / 5 * (P / 2 + c / 3)) / u + (P - c) / v = P := by
  intro u v
  have hw₀ : 0 < w := by linarith
  have hu : 1 < u := (one_lt_div (by linarith : 0 < w - 1)).mpr (by linarith)
  have hu₀ : 0 < u := by linarith
  have hv : 0 < v := div_pos (by positivity) (by linarith)
  refine ⟨hu₀, hv, ?_⟩
  have h : c / w + c / u = c := by
    unfold u
    rw [div_div_eq_mul_div]
    field_simp
    ring
  have h' : (P - c) / v = P - c - (3 / 5 * (P - c)) / u := by
    unfold v
    rw [div_div_eq_mul_div]
    field_simp
  calc
    _ = P - c + (c / w + c / u) := by
      rw [h']
      ring
    _ = P := by rw [h, sub_add_cancel]

/-- The dual weights for the trace, symmetric trace-free, and skew parts in (EV1). -/
theorem self_le_matrix (a : 𝔽) (h w : ℝ) (hw : 1 < w) (S N : 𝕄)
    (hs : Sᵀ = S) (ht : S.trace = 0) (hn : Nᵀ = -N) :
    let u := w / (w - 1)
    let v := 5 * u / (5 * u - 3)
    ‖h • a + Real.sqrt (6 / 5) • Matrix.toEuclideanLin S a -
      Real.sqrt 2 • Matrix.toEuclideanLin N a‖ ^ 2 ≤
      (w * h ^ 2 + u * ‖S‖ ^ 2 + v * ‖N‖ ^ 2) * ‖a‖ ^ 2 := by
  intro u v
  by_cases ha : a = 0
  · simp [ha]
  let y := h • a + Real.sqrt (6 / 5) • Matrix.toEuclideanLin S a -
    Real.sqrt 2 • Matrix.toEuclideanLin N a
  have hi := self_oc_five_inner y a
  obtain ⟨hu, hv, he⟩ := le_matrix_dual (‖y‖ ^ 2 * ‖a‖ ^ 2) (⟪y, a⟫ ^ 2) w hw
  have h₁ := le_matrix_row (‖a‖ ^ 2) (show 0 < w by linarith)
    (sq_nonneg h) (sq_nonneg ⟪y, a⟫) (X := h * ⟪y, a⟫) (le_of_eq (by ring))
  have h₂ := le_matrix_row (‖a‖ ^ 2) hu (sq_nonneg ‖S‖)
    (show 0 ≤ 6 / 5 * (‖y‖ ^ 2 * ‖a‖ ^ 2 / 2 + ⟪y, a⟫ ^ 2 / 3) by positivity)
    (X := Real.sqrt (6 / 5) * ⟪y, Matrix.toEuclideanLin S a⟫) (by
      rw [mul_pow, Real.sq_sqrt (by norm_num), mul_assoc]
      exact mul_le_mul_of_nonneg_left (self_oc_five_symm y a S hs ht) (by norm_num))
  have h₃ := le_matrix_row (‖a‖ ^ 2) hv (sq_nonneg ‖N‖) (sub_nonneg.mpr hi)
    (X := -(Real.sqrt 2 * ⟪y, Matrix.toEuclideanLin N a⟫)) (by
      rw [neg_sq, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith only [self_oc_five_skew y a N hn])
  have hy : ‖y‖ ^ 2 = h * ⟪y, a⟫ + Real.sqrt (6 / 5) * ⟪y, Matrix.toEuclideanLin S a⟫ -
      Real.sqrt 2 * ⟪y, Matrix.toEuclideanLin N a⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; unfold y
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right]
  change ‖y‖ ^ 2 ≤ _
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr ha) 2)
  linarith only [h₁, h₂, h₃, he, congrArg (fun z => z * ‖a‖ ^ 2) hy]

end HarmonicMap
