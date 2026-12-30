module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear and cubic shifts in the angular matrix

III.3B.3 of `main.tex`, (DE5). The radial mean cancels from both
coefficients, leaving the factor 99/128 in degree three.
-/

public section

namespace HarmonicMap

/-- The two low radial coefficients of the diagonal shift. -/
theorem self_hr_shift {s x α : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) (ha : 0 ≤ α)
    (h : α ^ 2 = s * x) :
    let M := 75 * Real.pi / 256
    let a := Real.sqrt 6 / (7 * M) * α
    let d := Real.sqrt (32 / 2079)
    let r := Real.sqrt (6 / 7)
    (M / r) * a = Real.sqrt 6 * (α / 7) / r ∧
      (M / (72 * d)) * a = Real.sqrt (16 * s / 6237) * (99 / 128) * Real.sqrt x := by
  intro M a d r
  have hm : 0 < M := by unfold M; positivity
  have hM : M * a = Real.sqrt 6 * (α / 7) := by
    rw [show M * a = Real.sqrt 6 * (α / 7) / M * M by unfold a; ring,
      div_mul_cancel₀ _ hm.ne']
  constructor
  · rw [div_mul_eq_mul_div, hM]
  · rw [div_mul_eq_mul_div, hM]
    unfold d
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow, div_pow, h, Real.sq_sqrt hx,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 / 2079),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 16 * s / 6237)]
    ring

end HarmonicMap
