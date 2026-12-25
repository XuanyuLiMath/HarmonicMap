module

public import HarmonicMap.SixSphere.LengthLaplace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# II.C.1: one-dimensional Beta integrals, part I (`main.tex` line 3496, 3531)

Explicit antiderivatives for the one-dimensional integrals `∫₀^∞ t^{-1/2}(1+t)^{-m/2} dt` at
`m = 3` and `m = 6`.  The substitution `v = √(t/(1+t))` turns `m = 3` into the rational
antiderivative
`2v` (value `2`) and `m = 6` into `(1/2)√t(1+t)^{-2} + (3/4)√t(1+t)^{-1} + (3/4)arctan√t`
(value `3π/8`).  Both the value and the integrability on `(0,∞)` are recorded.
-/

open MeasureTheory Real Filter Topology Set

@[expose] public section

namespace HarmonicMap

/-- The function `t ↦ √(t/(1+t))` tends to `1` at infinity. -/
theorem vfun_tendsto :
    Tendsto (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) atTop (𝓝 1) := by
  have hq : Tendsto (fun t : ℝ => t * (1 + t)⁻¹) atTop (𝓝 1) := by
    have h0 : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
      Tendsto.inv_tendsto_atTop (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    have hs : Tendsto (fun t : ℝ => 1 - (1 + t)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub h0
    rw [sub_zero] at hs
    refine hs.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have : (1:ℝ) + t ≠ 0 := by positivity
    field_simp
    ring
  have hcont : ContinuousAt (fun u : ℝ => u ^ ((1:ℝ)/2)) 1 :=
    Real.continuousAt_rpow_const 1 ((1:ℝ)/2) (Or.inl one_ne_zero)
  have hcomp := hcont.tendsto.comp hq
  rw [Real.one_rpow] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have ht1 : (0:ℝ) < 1 + t := by linarith
  rw [Function.comp_apply, Real.mul_rpow ht.le (inv_nonneg.mpr ht1.le), Real.inv_rpow ht1.le,
    ← Real.rpow_neg ht1.le]
  ring_nf

/-- `arctan (√t) → π/2`. -/
theorem arctan_sqrt_tendsto :
    Tendsto (fun t : ℝ => arctan (t ^ ((1:ℝ)/2))) atTop (𝓝 (π/2)) :=
  (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_rpow_atTop (by norm_num))

/-- `(1+t)^{-c} → 0` at infinity, for `c > 0`. -/
theorem one_add_rpow_neg_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => (1 + t) ^ (-c)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hc).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)

/-- `t^{1/2}(1+t)^{-c-1/2} → 0` at infinity, for `c > 0`. -/
theorem sqrt_mul_rpow_neg_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(c + 1/2))) atTop (𝓝 0) := by
  have hmul := vfun_tendsto.mul (one_add_rpow_neg_tendsto hc)
  rw [mul_zero] at hmul
  refine Tendsto.congr' ?_ hmul
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have ht1 : (0:ℝ) < 1 + t := by linarith
  rw [mul_assoc, ← Real.rpow_add ht1]
  ring_nf

/-! ### `m = 3` -/

/-- The antiderivative `2√(t/(1+t))` of `t^{-1/2}(1+t)^{-3/2}`. -/
private theorem hasDerivAt_anti3 (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => 2 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)))
      (t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(3:ℝ)/2)) t := by
  have ht0 : (0:ℝ) < t := ht
  have ht1 : (0:ℝ) < 1 + t := by linarith
  have hvd : HasDerivAt (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))
      ((1/2) * t ^ ((1:ℝ)/2 - 1) * (1 + t) ^ (-(1:ℝ)/2)
        + t ^ ((1:ℝ)/2) * (1 * (-(1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2 - 1))) t :=
    (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).mul
      (HasDerivAt.rpow_const ((hasDerivAt_id t).const_add 1) (Or.inl ht1.ne'))
  have hgd := hvd.const_mul 2
  convert hgd using 1
  set a := t ^ ((1:ℝ)/2) with ha
  set b := (1 + t) ^ ((1:ℝ)/2) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht0 _
  have hb0 : 0 < b := Real.rpow_pos_of_pos ht1 _
  have ha2 : a ^ 2 = t := by rw [ha, sq, ← Real.rpow_add ht0]; norm_num
  have hb2 : b ^ 2 = 1 + t := by rw [hb, sq, ← Real.rpow_add ht1]; norm_num
  have e0 : t ^ (-(1:ℝ)/2) = a⁻¹ := by
    rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg ht0.le, ha]
  have e1 : t ^ ((1:ℝ)/2 - 1) = a⁻¹ := by
    rw [show ((1:ℝ)/2 - 1) = -((1:ℝ)/2) by ring, Real.rpow_neg ht0.le, ha]
  have e2 : (1 + t) ^ (-(1:ℝ)/2) = b⁻¹ := by
    rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg ht1.le, hb]
  have e3 : (1 + t) ^ (-(1:ℝ)/2 - 1) = b⁻¹ * (1 + t)⁻¹ := by
    rw [show (-(1:ℝ)/2 - 1) = -((1:ℝ)/2) + (-1) by ring, Real.rpow_add ht1,
      Real.rpow_neg ht1.le, hb]
    simp only [Real.rpow_neg_one]
  have e4 : (1 + t) ^ (-(3:ℝ)/2) = b⁻¹ * (1 + t)⁻¹ := by
    rw [show (-(3:ℝ)/2) = -((1:ℝ)/2) + (-1) by ring, Real.rpow_add ht1, Real.rpow_neg ht1.le, hb]
    simp only [Real.rpow_neg_one]
  rw [e0, e1, e2, e3, e4, ← hb2]
  have hrel : b ^ 2 - a ^ 2 = 1 := by rw [hb2, ha2]; ring
  have hane : a ≠ 0 := ha0.ne'
  have hbne : b ≠ 0 := hb0.ne'
  field_simp
  linarith [hrel]

private theorem anti3_cont :
    ContinuousWithinAt (fun t : ℝ => 2 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))) (Ici 0) 0 := by
  apply ContinuousAt.continuousWithinAt
  have hv : ContinuousAt (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) 0 :=
    (Real.continuousAt_rpow_const 0 ((1:ℝ)/2) (Or.inr (by norm_num))).mul
      (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by norm_num)))
  exact hv.const_mul 2

private theorem anti3_tendsto :
    Tendsto (fun t : ℝ => 2 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))) atTop (𝓝 2) := by
  have := vfun_tendsto.const_mul 2
  simpa using this

/-- `lapB 3 = 2`. -/
theorem lapB_three_eq : lapB 3 = 2 := by
  have key := integral_Ioi_of_hasDerivAt_of_nonneg anti3_cont (fun t ht => hasDerivAt_anti3 t ht)
    (fun t ht => by have h : (0:ℝ) < t := ht; positivity) anti3_tendsto
  have hint : lapB 3 = ∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(3:ℝ)/2) := by rw [lapB]
  rw [hint, key]; norm_num

/-- `t^{-1/2}(1+t)^{-3/2}` is integrable on `(0,∞)`. -/
theorem lapB3_integrableOn :
    IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(3:ℝ)/2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg anti3_cont (fun t ht => hasDerivAt_anti3 t ht)
    (fun t ht => by have h : (0:ℝ) < t := ht; positivity) anti3_tendsto

/-! ### `m = 6` -/

/-- The antiderivative `(1/2)√t(1+t)^{-2} + (3/4)√t(1+t)^{-1} + (3/4)arctan√t` of
`t^{-1/2}(1+t)^{-3}`. -/
private theorem hasDerivAt_anti6 (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (1/2) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(2:ℝ)))
        + (3/4) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ))) + (3/4) * arctan (t ^ ((1:ℝ)/2)))
      (t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(6:ℝ)/2)) t := by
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
  have harc : HasDerivAt (fun t : ℝ => arctan (t ^ ((1:ℝ)/2)))
      ((1 + (t ^ ((1:ℝ)/2)) ^ 2)⁻¹ * ((1:ℝ)/2 * t ^ ((1:ℝ)/2 - 1))) t :=
    (hasDerivAt_arctan' _).comp t hp
  have hH := (((hp.mul hr2).const_mul (1/2 : ℝ)).add
    ((hp.mul hr1).const_mul (3/4 : ℝ))).add (harc.const_mul (3/4 : ℝ))
  convert hH using 1
  set a := t ^ ((1:ℝ)/2) with ha
  set u := (1 + t)⁻¹ with hu
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht0 _
  have hu0 : 0 < u := by rw [hu]; positivity
  have ha2 : a ^ 2 = t := by rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  have hurel : u * (1 + a ^ 2) = 1 := by rw [ha2, hu]; field_simp
  have ea : t ^ (-(1:ℝ)/2) = a⁻¹ := by
    rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg ht0.le, ha]
  have ea1 : t ^ ((1:ℝ)/2 - 1) = a⁻¹ := by
    rw [show ((1:ℝ)/2 - 1) = -((1:ℝ)/2) by ring, Real.rpow_neg ht0.le, ha]
  have hun : ∀ n : ℕ, (1 + t) ^ (-(n:ℝ)) = u ^ n := by
    intro n; rw [Real.rpow_neg ht1.le, Real.rpow_natCast, hu, inv_pow]
  have eu1 : (1 + t) ^ (-(1:ℝ)) = u := by have := hun 1; simpa using this
  have eu2 : (1 + t) ^ (-(2:ℝ)) = u ^ 2 := by have := hun 2; simpa using this
  have eu2' : (1 + t) ^ (-(2:ℝ) - 1) = u ^ 3 := by
    rw [show (-(2:ℝ) - 1) = -((3:ℕ):ℝ) by norm_num, hun 3]
  have eu1' : (1 + t) ^ (-(1:ℝ) - 1) = u ^ 2 := by
    rw [show (-(1:ℝ) - 1) = -((2:ℕ):ℝ) by norm_num, hun 2]
  have eu6 : (1 + t) ^ (-(6:ℝ)/2) = u ^ 3 := by
    rw [show (-(6:ℝ)/2) = -((3:ℕ):ℝ) by norm_num, hun 3]
  have earc : (1 + (a) ^ 2)⁻¹ = u := by rw [ha2, hu]
  rw [ea, ea1, eu1, eu2, eu2', eu1', eu6, earc]
  have hane : a ≠ 0 := ha0.ne'
  field_simp
  nlinarith [hurel, ha0, hu0, sq_nonneg a, sq_nonneg u, sq_nonneg (a*u), mul_pos ha0 hu0]

private theorem anti6_cont :
    ContinuousWithinAt (fun t : ℝ => (1/2) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(2:ℝ)))
        + (3/4) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ))) + (3/4) * arctan (t ^ ((1:ℝ)/2)))
      (Ici 0) 0 := by
  apply ContinuousAt.continuousWithinAt
  have h1 : ContinuousAt (fun t : ℝ => t ^ ((1:ℝ)/2)) 0 :=
    Real.continuousAt_rpow_const 0 ((1:ℝ)/2) (Or.inr (by norm_num))
  have hr2 : ContinuousAt (fun t : ℝ => (1 + t) ^ (-(2:ℝ))) 0 :=
    ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by norm_num))
  have hr1 : ContinuousAt (fun t : ℝ => (1 + t) ^ (-(1:ℝ))) 0 :=
    ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by norm_num))
  have harc : ContinuousAt (fun t : ℝ => arctan (t ^ ((1:ℝ)/2))) 0 :=
    continuous_arctan.continuousAt.comp h1
  exact (((h1.mul hr2).const_mul _).add ((h1.mul hr1).const_mul _)).add (harc.const_mul _)

private theorem anti6_tendsto :
    Tendsto (fun t : ℝ => (1/2) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(2:ℝ)))
        + (3/4) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ))) + (3/4) * arctan (t ^ ((1:ℝ)/2)))
      atTop (𝓝 (3 * π / 8)) := by
  have hz1 : Tendsto (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(2:ℝ))) atTop (𝓝 0) := by
    have := sqrt_mul_rpow_neg_tendsto (c := 3/2) (by norm_num)
    refine Tendsto.congr' ?_ this
    filter_upwards with t; norm_num
  have hz2 : Tendsto (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ))) atTop (𝓝 0) := by
    have := sqrt_mul_rpow_neg_tendsto (c := 1/2) (by norm_num)
    refine Tendsto.congr' ?_ this
    filter_upwards with t; norm_num
  have harc := arctan_sqrt_tendsto.const_mul (3/4 : ℝ)
  have hsum := ((hz1.const_mul (1/2 : ℝ)).add (hz2.const_mul (3/4 : ℝ))).add harc
  convert hsum using 2
  ring

/-- `lapB 6 = 3π/8`. -/
theorem lapB_six_eq : lapB 6 = 3 * π / 8 := by
  have key := integral_Ioi_of_hasDerivAt_of_nonneg anti6_cont (fun t ht => hasDerivAt_anti6 t ht)
    (fun t ht => by have h : (0:ℝ) < t := ht; positivity) anti6_tendsto
  have hint : lapB 6 = ∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(6:ℝ)/2) := by rw [lapB]
  rw [hint, key]; norm_num

/-- `t^{-1/2}(1+t)^{-3}` is integrable on `(0,∞)`. -/
theorem lapB6_integrableOn :
    IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(6:ℝ)/2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg anti6_cont (fun t ht => hasDerivAt_anti6 t ht)
    (fun t ht => by have h : (0:ℝ) < t := ht; positivity) anti6_tendsto

end HarmonicMap
