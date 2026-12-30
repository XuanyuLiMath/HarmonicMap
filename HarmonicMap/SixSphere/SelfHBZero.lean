module

public import HarmonicMap.Defs.SelfMode
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first two angular contraction squares

III.5D.1 of `main.tex`. Expanding the squares at zero and one gives
the mixed coefficients used in (LI) and (5A.1), respectively.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem hb_square (F Y : V) {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (h : c ^ 2 = 4 * x * y) :
    ‖Real.sqrt x • F - Real.sqrt y • Y‖ ^ 2 =
      x * ‖F‖ ^ 2 + y * ‖Y‖ ^ 2 - c * ⟪F, Y⟫ := by
  have he : c = 2 * Real.sqrt x * Real.sqrt y := by
    apply (sq_eq_sq₀ hc (by positivity)).mp
    rw [h, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
    ring
  simp only [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hx, Real.sq_sqrt hy, real_inner_smul_left, real_inner_smul_right, he]
  ring

/-- The angular constant and the lowering component of degree two in (LI). -/
theorem self_hb_zero (F Y : V) :
    ‖selfModeV 2 • F - selfModeU 0 • Y‖ ^ 2 =
      5 / 6 * ‖F‖ ^ 2 + 1 / 6 * ‖Y‖ ^ 2 - Real.sqrt 5 / 3 * ⟪F, Y⟫ := by
  have hv : selfModeV 2 = Real.sqrt (5 / 6) := by unfold selfModeV; congr 1; norm_num
  have hu : selfModeU 0 = Real.sqrt (1 / 6) := by unfold selfModeU; congr 1; norm_num
  rw [hv, hu]
  refine hb_square F Y (by norm_num) (by norm_num) (by positivity) ?_
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- The raising component of degree one and the lowering component of degree three in (5A.1). -/
theorem self_hb_one (F Y : V) :
    ‖selfModeV 3 • F - selfModeU 1 • Y‖ ^ 2 =
      0.75 * ‖F‖ ^ 2 + 0.25 * ‖Y‖ ^ 2 - Real.sqrt 3 / 2 * ⟪F, Y⟫ := by
  have hv : selfModeV 3 = Real.sqrt 0.75 := by unfold selfModeV; congr 1; norm_num
  have hu : selfModeU 1 = Real.sqrt 0.25 := by unfold selfModeU; congr 1; norm_num
  rw [hv, hu]
  refine hb_square F Y (by norm_num) (by norm_num) (by positivity) ?_
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

end HarmonicMap
