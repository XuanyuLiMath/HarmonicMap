module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum

/-!
# A weighted primitive for the even radial gaps

III.2D.1, `main.tex` lines 11526–11566. The even integrand has
equal integrals on the two half intervals. The weighted mean condition
therefore makes the primitive based at zero vanish at both endpoints.
-/

open MeasureTheory Set

public section

namespace HarmonicMap

/-- Integrate the centered even field from the equator to obtain three zero boundary values. -/
theorem self_gap_primitive (m n : ℕ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hm : (∫ t in (-1 : ℝ)..1, t ^ (2 * m) * (1 - t ^ 2) ^ n * f t) = 0) :
    ∃ G : ℝ → ℝ, ContinuousOn G (Icc (-1) 1) ∧ G (-1) = 0 ∧ G 0 = 0 ∧ G 1 = 0 ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt G (t ^ (2 * m) * (1 - t ^ 2) ^ n * f t) t := by
  let g := fun t : ℝ => t ^ (2 * m) * (1 - t ^ 2) ^ n * f t
  have hg : ContinuousOn g (Icc (-1) 1) :=
    ((continuousOn_id.pow (2 * m)).mul
      ((continuousOn_const.sub (continuousOn_id.pow 2)).pow n)).mul hf
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hz : (0 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have hz' : (0 : ℝ) ∈ uIcc (-1) 1 := by rwa [uIcc_of_le hab]
  have hi : IntervalIntegrable g volume (-1) 1 := hg.intervalIntegrable_of_Icc hab
  have heq : (∫ t in (0 : ℝ)..1, g t) = ∫ t in (-1 : ℝ)..0, g t := by
    calc
      _ = ∫ t in (0 : ℝ)..1, g (-t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        have ht' := uIcc_subset_Icc hz (right_mem_Icc.mpr hab) ht
        simp only [g, pow_mul, neg_sq, he t ht']
      _ = _ := by rw [intervalIntegral.integral_comp_neg g, neg_zero]
  have hs := (intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc_left hz')) (hi.mono_set (uIcc_subset_uIcc_right hz'))).trans hm
  rw [← heq, ← two_mul] at hs
  have hr := (mul_eq_zero.mp hs).resolve_left (by norm_num)
  refine ⟨fun z => ∫ t in (0 : ℝ)..z, g t, ?_, ?_, intervalIntegral.integral_same, hr, ?_⟩
  · rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval' hi hz'
  · change (∫ t in (0 : ℝ)..(-1), g t) = 0
    rw [intervalIntegral.integral_symm, ← heq, hr, neg_zero]
  · intro t ht
    have hc := hg.mono Ioo_subset_Icc_self
    have ht' : t ∈ uIcc (-1) 1 := Icc_subset_uIcc (Ioo_subset_Icc_self ht)
    exact intervalIntegral.integral_hasDerivAt_right (hi.mono_set (uIcc_subset_uIcc hz' ht'))
      (hc.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hc.continuousAt (isOpen_Ioo.mem_nhds ht))

end HarmonicMap
