module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Angular mean and quadratic moments

III.2A.1, `main.tex` lines 10495–10526. Rewrite the affine projection
in terms of the shifted mean and bound the two moment energies by
completing a square in the original mean and quadratic moment.
-/

public section

namespace HarmonicMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The two expressions for the affine projection P_q, with q = x - 1/7. -/
theorem self_angular_moment_projection (x : ℝ) (b μ : V) :
    let v := μ + (0.2 : ℝ) • b
    μ + (21 / 8 * (x - 1 / 7)) • b = (2.625 * x - 0.575) • b + v := by
  intro v
  unfold v
  rw [add_left_comm ((2.625 * x - 0.575) • b), ← add_smul,
    show 2.625 * x - 0.575 + 0.2 = 21 / 8 * (x - 1 / 7) by ring]

/-- The preliminary bounds for σ and g from the weighted moment estimate. -/
theorem self_angular_moments (b μ : V) :
    let v := μ + (0.2 : ℝ) • b
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    σ ≤ 0.60 * g ∧ g ≤ 228 * (0.15 * ‖b‖ ^ 2 + 6.5 * ‖μ‖ ^ 2) ∧
      (1.049 * (0.15 * ‖b‖ ^ 2 + 6.5 * ‖μ‖ ^ 2) ≤ 0.03857 → g < 8.4) := by
  intro v g σ
  have hg : g ≤ 228 * (0.15 * ‖b‖ ^ 2 + 6.5 * ‖μ‖ ^ 2) := by
    have h := sq_nonneg ‖(56 : ℝ) • μ - (3 : ℝ) • b‖
    unfold g v
    simp only [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left,
      real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h ⊢
    linarith only [h, sq_nonneg ‖μ‖]
  refine ⟨?_, hg, fun h => ?_⟩
  · unfold σ g
    linarith only [sq_nonneg ‖v‖]
  · linarith only [hg, h]

end HarmonicMap
