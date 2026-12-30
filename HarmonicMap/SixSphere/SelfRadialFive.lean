module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The radial gap five

III.2B.2 and III.2D.1, `main.tex` lines 11034–11038 and 11527–11565.
Centering the function at zero permits a direct square completion
on each half-interval. The boundary term is continuous at zero
because the difference quotient extends there by the derivative.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

private theorem radial_five_derivative {f : ℝ → ℝ} {t d : ℝ} (ht : t ≠ 0)
    (hs : 0 < 1 - t ^ 2) (hd : HasDerivAt f (d / (1 - t ^ 2)) t) :
    HasDerivAt (fun x => (1 - x ^ 2) ^ 3 * (f x - f 0) ^ 2 / x)
      ((1 - t ^ 2) ^ 2 * d ^ 2 - 5 * (1 - t ^ 2) ^ 2 * (f t - f 0) ^ 2 -
        (1 - t ^ 2) ^ 2 * (d - (f t - f 0) / t) ^ 2) t := by
  have h₁ := ((hasDerivAt_pow 2 t).const_sub 1).pow 3
  have h₂ := (hd.sub_const (f 0)).pow 2
  refine ((h₁.mul h₂).fun_div (hasDerivAt_id' t) ht).congr_deriv ?_
  norm_num
  field_simp
  ring

private theorem radial_five_compare {ψ F G : ℝ → ℝ}
    (hc : ContinuousOn ψ (Icc (-1) 1)) (hF : ContinuousOn F (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, t ≠ 0 → HasDerivAt ψ (F t - G t) t)
    (hg : ∀ t, 0 ≤ G t) :
    ψ 1 - ψ (-1) ≤ ∫ t in (-1 : ℝ)..1, F t := by
  have hL : (-1 : ℝ) ≤ 0 := by norm_num
  have hR : (0 : ℝ) ≤ 1 := by norm_num
  have sL : Icc (-1 : ℝ) 0 ⊆ Icc (-1) 1 := Icc_subset_Icc le_rfl hR
  have sR : Icc (0 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc hL le_rfl
  have left : ψ 0 - ψ (-1) ≤ ∫ t in (-1 : ℝ)..0, F t :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      (g' := fun t => F t - G t) hL (hc.mono sL)
      (fun t ht => (hd t ⟨ht.1, ht.2.trans_le hR⟩ ht.2.ne).hasDerivWithinAt)
      (hF.mono sL).integrableOn_Icc (fun t _ => sub_le_self _ (hg t))
  have right : ψ 1 - ψ 0 ≤ ∫ t in (0 : ℝ)..1, F t :=
    intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      (g' := fun t => F t - G t) hR (hc.mono sR)
      (fun t ht => (hd t ⟨hL.trans_lt ht.1, ht.2⟩ ht.1.ne').hasDerivWithinAt)
      (hF.mono sR).integrableOn_Icc (fun t _ => sub_le_self _ (hg t))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (ContinuousOn.intervalIntegrable_of_Icc hL (hF.mono sL))
    (ContinuousOn.intervalIntegrable_of_Icc hR (hF.mono sR))]
  linarith only [left, right]

/-- Gap five for the radial derivative, with the value at the equator as center. -/
theorem self_radial_five {f D : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    (∫ t in (-1 : ℝ)..1, 5 * (1 - t ^ 2) ^ 2 * (f t - f 0) ^ 2) ≤
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ 2 * D t ^ 2 := by
  let ψ := fun t : ℝ => (1 - t ^ 2) ^ 3 * (f t - f 0) ^ 2 / t
  let G := fun t : ℝ => (1 - t ^ 2) ^ 2 * (D t - (f t - f 0) / t) ^ 2
  have cs : ContinuousOn (fun t : ℝ => 1 - t ^ 2) (Icc (-1) 1) :=
    continuousOn_const.sub (continuousOn_id.pow 2)
  have cg : ContinuousOn (fun t => f t - f 0) (Icc (-1) 1) := hf.sub continuousOn_const
  have cq : ContinuousOn (dslope f 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
      ⟨hf, (hd 0 (by norm_num)).differentiableAt⟩
  have hc : ContinuousOn ψ (Icc (-1) 1) := by
    refine (((cs.pow 3).mul cg).mul cq).congr fun t _ => ?_
    change ψ t = (1 - t ^ 2) ^ 3 * (f t - f 0) * dslope f 0 t
    by_cases ht : t = 0
    · simp [ψ, ht]
    rw [dslope_of_ne f ht, slope_def_field, sub_zero]
    unfold ψ
    ring
  have cL : ContinuousOn (fun t => 5 * (1 - t ^ 2) ^ 2 * (f t - f 0) ^ 2) (Icc (-1) 1) :=
    (continuousOn_const.mul (cs.pow 2)).mul (cg.pow 2)
  have cR : ContinuousOn (fun t => (1 - t ^ 2) ^ 2 * D t ^ 2) (Icc (-1) 1) :=
    (cs.pow 2).mul (hD.pow 2)
  have hF : ContinuousOn (fun t => (1 - t ^ 2) ^ 2 * D t ^ 2 -
      5 * (1 - t ^ 2) ^ 2 * (f t - f 0) ^ 2) (Icc (-1) 1) := cR.sub cL
  have hgap := radial_five_compare (G := G) hc hF (fun t ht hne =>
    radial_five_derivative hne (by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]) (hd t ht))
    (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  rw [intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable_of_Icc hab cR)
    (ContinuousOn.intervalIntegrable_of_Icc hab cL)] at hgap
  exact sub_nonneg.mp ((show (0 : ℝ) = ψ 1 - ψ (-1) by norm_num [ψ]).le.trans hgap)

end HarmonicMap
