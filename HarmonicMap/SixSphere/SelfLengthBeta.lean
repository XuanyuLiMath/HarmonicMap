module

public import HarmonicMap.SixSphere.LengthBeta

/-!
# Inverse-moment constants for the first two self-map comparisons

III.1.6 and III.1.8, `main.tex` lines 5451–5470 and 6299–6318.
Use the one-dimensional integrals of II.C.1 to bound the ratio at the
two additional exponents `4` and `700/251`.
-/

open MeasureTheory Real Filter Topology Set

public section

namespace HarmonicMap

/-- The primitive of the rank-four integrand on the positive half-line. -/
private theorem hasDerivAt_lapB_four (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2) / (1 + x) + arctan (x ^ ((1 : ℝ) / 2)))
      (t ^ (-(1 : ℝ) / 2) * (1 + t) ^ (-(4 : ℝ) / 2)) t := by
  have ht1 : 0 < 1 + t := by positivity
  have hp : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2))
      (1 / 2 * t ^ ((1 : ℝ) / 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hd : HasDerivAt (fun x : ℝ => 1 + x) 1 t := (hasDerivAt_id t).const_add 1
  have ha : HasDerivAt (fun x : ℝ => arctan (x ^ ((1 : ℝ) / 2)))
      ((1 + (t ^ ((1 : ℝ) / 2)) ^ 2)⁻¹ * (1 / 2 * t ^ ((1 : ℝ) / 2 - 1))) t :=
    (hasDerivAt_arctan' _).comp t hp
  convert (hp.div hd ht1.ne').add ha using 1
  have hs : (t ^ ((1 : ℝ) / 2)) ^ 2 = t := by
    rw [sq, ← Real.rpow_add ht]
    norm_num
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num,
    show -(1 : ℝ) / 2 = -(1 / 2) by norm_num, Real.rpow_neg ht.le,
    show -(4 : ℝ) / 2 = -2 by norm_num, Real.rpow_neg ht1.le, Real.rpow_two, hs]
  have ht0 : 0 < t ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos ht _
  field_simp
  linarith only [hs]

/-- The integral at rank four equals `π / 2` (III.1.6). -/
theorem lapB_four_eq : lapB 4 = π / 2 := by
  have hp : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 2)) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
  have hd : ContinuousAt (fun x : ℝ => 1 + x) 0 := continuousAt_const.add continuousAt_id
  have hc : ContinuousWithinAt
      (fun x : ℝ => x ^ ((1 : ℝ) / 2) / (1 + x) + arctan (x ^ ((1 : ℝ) / 2))) (Ici 0) 0 :=
    ((hp.div hd (by norm_num)).add (continuous_arctan.continuousAt.comp hp)).continuousWithinAt
  have hz : Tendsto (fun x : ℝ => x ^ ((1 : ℝ) / 2) / (1 + x)) atTop (𝓝 0) := by
    have h := sqrt_mul_rpow_neg_tendsto (c := 1 / 2) (by norm_num)
    rw [show -((1 : ℝ) / 2 + 1 / 2) = -1 by norm_num] at h
    simpa only [Real.rpow_neg_one, div_eq_mul_inv] using h
  have hlim := hz.add arctan_sqrt_tendsto
  rw [zero_add] at hlim
  have h := integral_Ioi_of_hasDerivAt_of_nonneg hc (fun t ht => hasDerivAt_lapB_four t ht)
    (fun t ht => by have : 0 < t := ht; positivity) hlim
  rw [lapB, h]
  norm_num

/-- III.1.8, the ratio at the lower rank for `d ≤ .75`. -/
theorem self_chiRatioBound_four : chiRatioBound 4 ≤ 1.186 := by
  refine chiRatioBound_le (by norm_num) (by positivity) lapB_four_eq.ge ?_
  nlinarith only [Real.pi_gt_d4, Real.pi_pos]

/-- III.1.8, the ratio at the lower rank for `d ≤ 1.51`. -/
theorem self_chiRatioBound_wide : chiRatioBound (700 / 251) ≤ 1.856 := by
  have h : lapB 3 ≤ lapB (700 / 251) := by
    unfold lapB
    refine setIntegral_mono_on lapB3_integrableOn
      (lapB_integrableOn (m := 700 / 251) (by norm_num)) measurableSet_Ioi ?_
    intro t ht
    have ht0 : 0 < t := ht
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + t) (by norm_num))
      (Real.rpow_pos_of_pos ht0 _).le
  rw [lapB_three_eq] at h
  exact chiRatioBound_le (by norm_num) (by norm_num) h (by norm_num)

end HarmonicMap
