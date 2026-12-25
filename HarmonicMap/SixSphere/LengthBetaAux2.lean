module

public import HarmonicMap.SixSphere.LengthBetaAux
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# II.C.1: one-dimensional Beta integrals, part II (`main.tex` lines 3533–3543)

The remaining one-dimensional facts: `∫₀^∞ t^{1/2}(1+t)^{-4} dt = π/16` (antiderivative with an
arctan term), integrability of `t^{-1/2}(1+t)^{-c}` for `c ≥ 1` (dominated by the integrable
`t^{-1/2}(1+t)^{-1}`, whose antiderivative is `2 arctan√t`), and the Bernoulli lower bound
`(1+t)^{-35/12} ≥ (1+t)^{-3} + (1/12) t (1+t)^{-4}`.
-/

open MeasureTheory Real Filter Topology Set

@[expose] public section

namespace HarmonicMap

/-! ### `∫ t^{1/2}(1+t)^{-4} = π/16` -/

/-- The antiderivative of `t^{1/2}(1+t)^{-4}`. -/
private theorem hasDerivAt_anti4 (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (1/12) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(2:ℝ)))
        + (1/8) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)))
        - (1/3) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(3:ℝ)))
        + (1/8) * arctan (t ^ ((1:ℝ)/2)))
      (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(4:ℝ))) t := by
  have ht0 : (0:ℝ) < t := ht
  have ht1 : (0:ℝ) < 1 + t := by linarith
  have hp : HasDerivAt (fun t : ℝ => t ^ ((1:ℝ)/2)) ((1:ℝ)/2 * t ^ ((1:ℝ)/2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hr2 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-(2:ℝ)))
      (1 * (-(2:ℝ)) * (1 + t) ^ (-(2:ℝ) - 1)) t :=
    HasDerivAt.rpow_const ((hasDerivAt_id t).const_add 1) (Or.inl ht1.ne')
  have hr1 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-(1:ℝ)))
      (1 * (-(1:ℝ)) * (1 + t) ^ (-(1:ℝ) - 1)) t :=
    HasDerivAt.rpow_const ((hasDerivAt_id t).const_add 1) (Or.inl ht1.ne')
  have hr3 : HasDerivAt (fun t : ℝ => (1 + t) ^ (-(3:ℝ)))
      (1 * (-(3:ℝ)) * (1 + t) ^ (-(3:ℝ) - 1)) t :=
    HasDerivAt.rpow_const ((hasDerivAt_id t).const_add 1) (Or.inl ht1.ne')
  have harc : HasDerivAt (fun t : ℝ => arctan (t ^ ((1:ℝ)/2)))
      ((1 + (t ^ ((1:ℝ)/2)) ^ 2)⁻¹ * ((1:ℝ)/2 * t ^ ((1:ℝ)/2 - 1))) t :=
    (hasDerivAt_arctan' _).comp t hp
  have hG := ((((hp.mul hr2).const_mul (1/12 : ℝ)).add ((hp.mul hr1).const_mul (1/8 : ℝ))).sub
    ((hp.mul hr3).const_mul (1/3 : ℝ))).add (harc.const_mul (1/8 : ℝ))
  convert hG using 1
  set a := t ^ ((1:ℝ)/2) with ha
  set u := (1 + t)⁻¹ with hu
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht0 _
  have hu0 : 0 < u := by rw [hu]; positivity
  have ha2 : a ^ 2 = t := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hurel : u * (1 + a ^ 2) = 1 := by rw [ha2, hu]; field_simp
  have ea1 : t ^ ((1:ℝ)/2 - 1) = a⁻¹ := by
    rw [show ((1:ℝ)/2 - 1) = -((1:ℝ)/2) by ring, Real.rpow_neg ht0.le, ha]
  have hun : ∀ n : ℕ, (1 + t) ^ (-(n:ℝ)) = u ^ n := by
    intro n; rw [Real.rpow_neg ht1.le, Real.rpow_natCast, hu, inv_pow]
  have eu1 : (1 + t) ^ (-(1:ℝ)) = u := by have := hun 1; simpa using this
  have eu2 : (1 + t) ^ (-(2:ℝ)) = u ^ 2 := by have := hun 2; simpa using this
  have eu3 : (1 + t) ^ (-(3:ℝ)) = u ^ 3 := by have := hun 3; simpa using this
  have eu4 : (1 + t) ^ (-(4:ℝ)) = u ^ 4 := by have := hun 4; simpa using this
  have eu2' : (1 + t) ^ (-(2:ℝ) - 1) = u ^ 3 := by
    rw [show (-(2:ℝ) - 1) = -((3:ℕ):ℝ) by norm_num, hun 3]
  have eu1' : (1 + t) ^ (-(1:ℝ) - 1) = u ^ 2 := by
    rw [show (-(1:ℝ) - 1) = -((2:ℕ):ℝ) by norm_num, hun 2]
  have eu3' : (1 + t) ^ (-(3:ℝ) - 1) = u ^ 4 := by
    rw [show (-(3:ℝ) - 1) = -((4:ℕ):ℝ) by norm_num, hun 4]
  have earc : (1 + (a) ^ 2)⁻¹ = u := by rw [ha2, hu]
  rw [ea1, eu1, eu2, eu3, eu4, eu2', eu1', eu3', earc]
  have hane : a ≠ 0 := ha0.ne'
  field_simp
  nlinarith [hurel, ha0, hu0, sq_nonneg a, sq_nonneg u, sq_nonneg (a*u), mul_pos ha0 hu0]

private theorem anti4_cont :
    ContinuousWithinAt (fun t : ℝ => (1/12) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(2:ℝ)))
        + (1/8) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)))
        - (1/3) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(3:ℝ)))
        + (1/8) * arctan (t ^ ((1:ℝ)/2))) (Ici 0) 0 := by
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun t : ℝ => t ^ ((1:ℝ)/2)) 0 :=
    Real.continuousAt_rpow_const 0 ((1:ℝ)/2) (Or.inr (by norm_num))
  have hr2 : ContinuousAt (fun t : ℝ => (1 + t) ^ (-(2:ℝ))) 0 :=
    ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by norm_num))
  have hr1 : ContinuousAt (fun t : ℝ => (1 + t) ^ (-(1:ℝ))) 0 :=
    ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by norm_num))
  have hr3 : ContinuousAt (fun t : ℝ => (1 + t) ^ (-(3:ℝ))) 0 :=
    ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by norm_num))
  have harc : ContinuousAt (fun t : ℝ => arctan (t ^ ((1:ℝ)/2))) 0 :=
    continuous_arctan.continuousAt.comp h1
  exact ((((h1.mul hr2).const_mul _).add ((h1.mul hr1).const_mul _)).sub
    ((h1.mul hr3).const_mul _)).add (harc.const_mul _)

private theorem anti4_tendsto :
    Tendsto (fun t : ℝ => (1/12) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(2:ℝ)))
        + (1/8) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)))
        - (1/3) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(3:ℝ)))
        + (1/8) * arctan (t ^ ((1:ℝ)/2))) atTop (𝓝 (π/16)) := by
  have hz2 : Tendsto (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(2:ℝ))) atTop (𝓝 0) := by
    have := sqrt_mul_rpow_neg_tendsto (c := 3/2) (by norm_num)
    refine Tendsto.congr' ?_ this; filter_upwards with t; norm_num
  have hz1 : Tendsto (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ))) atTop (𝓝 0) := by
    have := sqrt_mul_rpow_neg_tendsto (c := 1/2) (by norm_num)
    refine Tendsto.congr' ?_ this; filter_upwards with t; norm_num
  have hz3 : Tendsto (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(3:ℝ))) atTop (𝓝 0) := by
    have := sqrt_mul_rpow_neg_tendsto (c := 5/2) (by norm_num)
    refine Tendsto.congr' ?_ this; filter_upwards with t; norm_num
  have harc := arctan_sqrt_tendsto.const_mul (1/8 : ℝ)
  have hsum := (((hz2.const_mul (1/12 : ℝ)).add (hz1.const_mul (1/8 : ℝ))).sub
    (hz3.const_mul (1/3 : ℝ))).add harc
  convert hsum using 2
  ring

/-- `∫₀^∞ t^{1/2}(1+t)^{-4} dt = π/16`. -/
theorem lapB_four_moment :
    ∫ t in Ioi (0:ℝ), t ^ ((1:ℝ)/2) * (1 + t) ^ (-(4:ℝ)) = π / 16 := by
  have key := integral_Ioi_of_hasDerivAt_of_nonneg anti4_cont (fun t ht => hasDerivAt_anti4 t ht)
    (fun t ht => by have h : (0:ℝ) < t := ht; positivity) anti4_tendsto
  rw [key]; norm_num

/-- `t^{1/2}(1+t)^{-4}` is integrable on `(0,∞)`. -/
theorem lapB4_integrableOn :
    IntegrableOn (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(4:ℝ))) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg anti4_cont (fun t ht => hasDerivAt_anti4 t ht)
    (fun t ht => by have h : (0:ℝ) < t := ht; positivity) anti4_tendsto

/-! ### Integrability of `t^{-1/2}(1+t)^{-c}` for `c ≥ 1` -/

/-- The antiderivative `2 arctan √t` of `t^{-1/2}(1+t)^{-1}`. -/
private theorem hasDerivAt_antiA (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => 2 * arctan (t ^ ((1:ℝ)/2)))
      (t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(1:ℝ))) t := by
  have ht0 : (0:ℝ) < t := ht
  have ht1 : (0:ℝ) < 1 + t := by linarith
  have hp : HasDerivAt (fun t : ℝ => t ^ ((1:ℝ)/2)) ((1:ℝ)/2 * t ^ ((1:ℝ)/2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have harc : HasDerivAt (fun t : ℝ => arctan (t ^ ((1:ℝ)/2)))
      ((1 + (t ^ ((1:ℝ)/2)) ^ 2)⁻¹ * ((1:ℝ)/2 * t ^ ((1:ℝ)/2 - 1))) t :=
    (hasDerivAt_arctan' _).comp t hp
  convert harc.const_mul 2 using 1
  set a := t ^ ((1:ℝ)/2) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht0 _
  have ha2 : a ^ 2 = t := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have ea : t ^ (-(1:ℝ)/2) = a⁻¹ := by
    rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg ht0.le, ha]
  have ea1 : t ^ ((1:ℝ)/2 - 1) = a⁻¹ := by
    rw [show ((1:ℝ)/2 - 1) = -((1:ℝ)/2) by ring, Real.rpow_neg ht0.le, ha]
  have earc : (1 + (a) ^ 2)⁻¹ = (1 + t)⁻¹ := by rw [ha2]
  have eu1 : (1 + t) ^ (-(1:ℝ)) = (1 + t)⁻¹ := by rw [Real.rpow_neg ht1.le, Real.rpow_one]
  rw [ea, ea1, earc, eu1]
  ring

private theorem antiA_cont :
    ContinuousWithinAt (fun t : ℝ => 2 * arctan (t ^ ((1:ℝ)/2))) (Ici 0) 0 := by
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun t : ℝ => t ^ ((1:ℝ)/2)) 0 :=
    Real.continuousAt_rpow_const 0 ((1:ℝ)/2) (Or.inr (by norm_num))
  exact (continuous_arctan.continuousAt.comp h1).const_mul 2

private theorem antiA_tendsto :
    Tendsto (fun t : ℝ => 2 * arctan (t ^ ((1:ℝ)/2))) atTop (𝓝 π) := by
  have := arctan_sqrt_tendsto.const_mul 2
  have h2 : 2 * (π/2) = π := by ring
  rw [h2] at this; exact this

/-- `t^{-1/2}(1+t)^{-1}` is integrable on `(0,∞)`. -/
theorem baseline_integrableOn :
    IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(1:ℝ))) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg antiA_cont (fun t ht => hasDerivAt_antiA t ht)
    (fun t ht => by have h : (0:ℝ) < t := ht; positivity) antiA_tendsto

/-- `t^{-1/2}(1+t)^{-c}` is integrable on `(0,∞)` for `c ≥ 1`, dominated by `t^{-1/2}(1+t)^{-1}`. -/
theorem sqrtinv_rpow_integrableOn {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-c)) (Ioi 0) := by
  refine baseline_integrableOn.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    exact ((Real.continuousAt_rpow_const t _ (Or.inl ht0.ne')).mul
      (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id)
        (Or.inl (by linarith : (1:ℝ) + t ≠ 0)))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (1:ℝ) ≤ 1 + t := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.rpow_pos_of_pos ht0 _))
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)

/-! ### Bernoulli lower bound for `m = 35/6` -/

/-- `(1+t)^{-35/12} ≥ (1+t)^{-3} + (1/12) t (1+t)^{-4}` (Bernoulli for exponent `13/12 > 1`). -/
theorem rpow_lower_356 (t : ℝ) (ht : 0 < t) :
    (1 + t) ^ (-(3:ℝ)) + (1/12) * (t * (1 + t) ^ (-(4:ℝ))) ≤ (1 + t) ^ (-(35:ℝ)/12) := by
  have ht1 : (0:ℝ) < 1 + t := by linarith
  have hbern : 1 + (13/12) * t ≤ (1 + t) ^ ((13:ℝ)/12) :=
    one_add_mul_self_le_rpow_one_add (by linarith) (by norm_num)
  have h4 : (0:ℝ) < (1 + t) ^ (-(4:ℝ)) := Real.rpow_pos_of_pos ht1 _
  have hR : (1 + t) ^ ((13:ℝ)/12) * (1 + t) ^ (-(4:ℝ)) = (1 + t) ^ (-(35:ℝ)/12) := by
    rw [← Real.rpow_add ht1]; norm_num
  have h3 : (1 + t) * (1 + t) ^ (-(4:ℝ)) = (1 + t) ^ (-(3:ℝ)) := by
    rw [mul_comm, ← Real.rpow_add_one ht1.ne']; norm_num
  calc (1 + t) ^ (-(3:ℝ)) + (1/12) * (t * (1 + t) ^ (-(4:ℝ)))
      = (1 + (13/12) * t) * (1 + t) ^ (-(4:ℝ)) := by rw [← h3]; ring
    _ ≤ (1 + t) ^ ((13:ℝ)/12) * (1 + t) ^ (-(4:ℝ)) := mul_le_mul_of_nonneg_right hbern h4.le
    _ = (1 + t) ^ (-(35:ℝ)/12) := hR

end HarmonicMap
