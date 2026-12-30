module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary terms in the even radial gaps

III.2D.1, `main.tex` lines 11526–11566. The primitive vanishes at
the equator and both poles. Its derivative shares the weight of the
denominator's derivative, so the derivative ratio tends to zero.
-/

open Filter Set
open scoped Topology

public section

namespace HarmonicMap

private theorem gap_quotient_limit {f G w q P : ℝ → ℝ} {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) (hf : ContinuousOn f (Icc (-1) 1))
    (hG : ContinuousOn G (Icc (-1) 1)) (hq : Continuous q) (hP : Continuous P)
    (hGa : G a = 0) (hqa : q a = 0) (hPa : P a ≠ 0)
    (hw : ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → w t ≠ 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt G (w t * f t) t)
    (hdq : ∀ t, HasDerivAt q (w t * P t) t) :
    ContinuousWithinAt (fun t => G t ^ 2 / q t) (Icc (-1) 1) a := by
  let S := Icc (-1 : ℝ) 1 \ {a}
  have hne (b : ℝ) : ∀ᶠ t in 𝓝[S] a, t ≠ b := by
    by_cases h : a = b
    · subst b
      exact eventually_mem_nhdsWithin.mono fun _ ht => ht.2
    · exact eventually_ne_nhdsWithin h
  have hi : ∀ᶠ t in 𝓝[S] a, t ∈ Ioo (-1 : ℝ) 1 := by
    filter_upwards [eventually_mem_nhdsWithin, hne (-1), hne 1] with t ht hl hr
    exact ⟨lt_of_le_of_ne ht.1.1 hl.symm, lt_of_le_of_ne ht.1.2 hr⟩
  have hw' : ∀ᶠ t in 𝓝[S] a, w t ≠ 0 :=
    (hi.and (hne 0)).mono fun t h => hw t h.1 h.2
  have hG' : Tendsto G (𝓝[S] a) (𝓝 0) := by
    simpa only [hGa] using ((hG a ha).mono (show S ⊆ Icc (-1) 1 from sdiff_subset)).tendsto
  have hq' : Tendsto q (𝓝[S] a) (𝓝 0) := by
    simpa only [hqa] using (hq.continuousWithinAt (s := S) (x := a)).tendsto
  have hP' : Tendsto P (𝓝[S] a) (𝓝 (P a)) := hP.continuousWithinAt
  have hf' : Tendsto f (𝓝[S] a) (𝓝 (f a)) := (hf a ha).mono sdiff_subset
  rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt]
  change Tendsto _ (𝓝[S] a) (𝓝 (G a ^ 2 / q a))
  rw [hqa, div_zero]
  refine HasDerivWithinAt.lhopital_zero_nhdsWithin_convex (convex_Icc (-1) 1)
    (f := fun t => G t ^ 2) (g := q) (f' := fun t => w t * (2 * G t * f t))
    (g' := fun t => w t * P t) ?_ ?_ ?_ ?_ hq' ?_
  · filter_upwards [hi] with t ht
    refine HasDerivAt.hasDerivWithinAt (((hd t ht).fun_pow 2).congr_deriv ?_)
    norm_num
    ring
  · exact Eventually.of_forall fun t => (hdq t).hasDerivWithinAt
  · exact (hw'.and (hP'.eventually_ne hPa)).mono fun _ h => mul_ne_zero h.1 h.2
  · simpa using hG'.pow 2
  · have h : Tendsto (fun t => 2 * G t * f t / P t) (𝓝[S] a) (𝓝 0) := by
      have h := (((tendsto_const_nhds (x := (2 : ℝ))).mul hG').mul hf').div hP' hPa
      rw [mul_zero, zero_mul, zero_div] at h
      exact h
    exact h.congr' (hw'.mono fun _ ht => (mul_div_mul_left _ _ ht).symm)

/-- The square of the weighted primitive divided by the boundary factor extends
continuously across all three zeros of the denominator. -/
theorem self_gap_endpoint (m n : ℕ) {f G : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hG : ContinuousOn G (Icc (-1) 1)) (hL : G (-1) = 0) (hZ : G 0 = 0) (hR : G 1 = 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt G (t ^ (2 * m) * (1 - t ^ 2) ^ n * f t) t) :
    ContinuousOn (fun t => G t ^ 2 / (t ^ (2 * m + 1) * (1 - t ^ 2) ^ (n + 1)))
      (Icc (-1) 1) := by
  let w := fun t : ℝ => t ^ (2 * m) * (1 - t ^ 2) ^ n
  let q := fun t : ℝ => t ^ (2 * m + 1) * (1 - t ^ 2) ^ (n + 1)
  let P := fun t : ℝ => (2 * (m : ℝ) + 1) * (1 - t ^ 2) - 2 * (n + 1) * t ^ 2
  have hq : Continuous q := by unfold q; fun_prop
  have hP : Continuous P := by unfold P; fun_prop
  have hw (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) (h : t ≠ 0) : w t ≠ 0 := by
    have hs := sub_ne_zero.mpr (sq_ne_one_iff.mpr ⟨ht.2.ne, ht.1.ne'⟩).symm
    exact mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ hs)
  have hdq (t : ℝ) : HasDerivAt q (w t * P t) t := by
    refine ((hasDerivAt_pow (2 * m + 1) t).fun_mul
      (((hasDerivAt_pow 2 t).const_sub 1).fun_pow (n + 1))).congr_deriv ?_
    norm_num [w, P, pow_succ]
    ring
  intro a ha
  by_cases hqa : q a = 0
  · have hz : G a = 0 ∧ P a ≠ 0 := by
      by_cases h : a = 0
      · subst a
        refine ⟨hZ, ?_⟩
        simp only [P, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_one, mul_zero]
        positivity
      have hs : 1 - a ^ 2 = 0 := by
        by_contra hn
        exact (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ hn)) hqa
      have hp : P a ≠ 0 := by
        unfold P
        rw [hs, mul_zero, zero_sub, neg_ne_zero]
        exact mul_ne_zero (by positivity) (pow_ne_zero _ h)
      refine ⟨?_, hp⟩
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp hs).symm with rfl | rfl
      · exact hR
      · exact hL
    exact gap_quotient_limit ha hf hG hq hP hz.1 hqa hz.2 hw hd hdq
  · exact ((hG a ha).pow 2).div hq.continuousWithinAt hqa

end HarmonicMap
