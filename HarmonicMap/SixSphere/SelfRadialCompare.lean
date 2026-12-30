module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# Comparison of radial boundary terms

III.2D.1, `main.tex` lines 11526–11566. Apply the fundamental theorem
on each half of the height interval. The subtracted squares need
no separate integrability assumption.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

/-- Continuous upper bound for the derivative off the equator. -/
theorem self_radial_compare {ψ F G : ℝ → ℝ}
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

end HarmonicMap
