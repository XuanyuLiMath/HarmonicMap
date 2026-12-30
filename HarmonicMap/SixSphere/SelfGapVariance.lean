module

public import Mathlib.MeasureTheory.Function.L2Space
import HarmonicMap.Analysis.L2Parseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Changing the center in a radial variance

III.2D.1, `main.tex` lines 11567–11575. Project the constant
function off the weight before applying Cauchy–Schwarz. Keeping
the total mass explicit allows the same estimate for both measures.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem gap_variance_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) (t : ℝ) (h : ⟪y, x⟫ = 0) :
    ⟪y, z⟫ ^ 2 * ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖y‖ ^ 2 * ‖x - t • z‖ ^ 2 := by
  by_cases hy : y = 0
  · simp [hy]
  have hcs := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (‖y‖ ^ 2 • z - ⟪y, z⟫ • y) x) 2
  rw [sq_abs, inner_sub_left, real_inner_smul_left, real_inner_smul_left, h, mul_zero,
    sub_zero, mul_pow, mul_pow, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x z, real_inner_comm y z] at hcs
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hcs
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (norm_pos_iff.mpr hy))).mp
  linarith only [hcs, sq_nonneg (‖y‖ ^ 2 * (⟪x, z⟫ - t * ‖z‖ ^ 2))]

/-- Mean replacement when both measures are expressed with respect to
the same base measure. The weight g may vanish. -/
theorem self_gap_weighted {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f w g : α → ℝ} (c d : ℝ) (hf : MemLp (fun t => g t * (f t - d)) 2 μ)
    (hw : MemLp w 2 μ) (hg : MemLp g 2 μ)
    (h : (∫ t, w t * (g t * (f t - d)) ∂μ) = 0) :
    (∫ t, w t * g t ∂μ) ^ 2 * (∫ t, g t ^ 2 * (f t - d) ^ 2 ∂μ) ≤
      (∫ t, g t ^ 2 ∂μ) * (∫ t, w t ^ 2 ∂μ) * (∫ t, g t ^ 2 * (f t - c) ^ 2 ∂μ) := by
  let x := hf.toLp _
  let y := hw.toLp _
  let z := hg.toLp _
  have hx : ⇑x =ᵐ[μ] fun t => g t * (f t - d) := hf.coeFn_toLp
  have hy : ⇑y =ᵐ[μ] w := hw.coeFn_toLp
  have hz : ⇑z =ᵐ[μ] g := hg.coeFn_toLp
  have ho : ⟪y, x⟫ = 0 := (inner_eq_integral_of_aeeq y x hy hx).trans h
  have hc : ⇑(x - (c - d) • z) =ᵐ[μ] fun t => g t * (f t - c) := by
    filter_upwards [Lp.coeFn_sub x ((c - d) • z), Lp.coeFn_smul (c - d) z, hx, hz]
      with t h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, smul_eq_mul, h₃, h₄]
    ring
  have he := gap_variance_inner x y z (c - d) ho
  simp only [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq y z hy hz,
    inner_eq_integral_of_aeeq x x hx hx, inner_eq_integral_of_aeeq z z hz hz,
    inner_eq_integral_of_aeeq y y hy hy, inner_eq_integral_of_aeeq _ _ hc hc,
    ← sq, mul_pow] at he
  exact he

/-- A variance about any center controls the squared distance from a weighted mean,
with the loss determined by the first two moments of the weight. -/
theorem self_gap_variance {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f w : α → ℝ} (hf : MemLp f 2 μ) (hw : MemLp w 2 μ) (c d : ℝ)
    (h : (∫ t, w t * (f t - d) ∂μ) = 0) :
    (∫ t, w t ∂μ) ^ 2 * (∫ t, (f t - d) ^ 2 ∂μ) ≤
      (∫ _ : α, (1 : ℝ) ∂μ) * (∫ t, w t ^ 2 ∂μ) * (∫ t, (f t - c) ^ 2 ∂μ) := by
  have hd : MemLp (fun t => (1 : ℝ) * (f t - d)) 2 μ := by
    simp only [one_mul]
    exact hf.sub (memLp_const d)
  simpa only [one_pow, one_mul, mul_one] using
    self_gap_weighted (g := fun _ => 1) (f := f) c d hd hw (memLp_const 1)
      (by simpa only [one_mul] using h)

end HarmonicMap
