module

public import P2.LengthLaplace
public import P2.LengthBetaAux2
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# II.C.1: the one-dimensional Beta integrals

`main.tex` line 3531.  The one-dimensional integrals `lapB m = ∫₀^∞ t^{-1/2} (1+t)^{-m/2} dt` are
evaluated by the substitution `v = √(t/(1+t))`, under which `lapB m = 2 ∫₀¹ (1-v²)^{(m-3)/2} dv`.
For `m = 5` and `m = 7` the integrand is a polynomial in `v` and the value is rational:
`lapB 5 = 4/3`, `lapB 7 = 16/15`.  These are proved here from the explicit antiderivatives
`2v - (2/3) v³` and `2v - (4/3) v³ + (2/5) v⁵` of `t^{-1/2}(1+t)^{-5/2}` and
`t^{-1/2}(1+t)^{-7/2}`.  The remaining three lower bounds `lapB (140/47) ≥ 2`, `lapB 6 ≥ 3π/8`
and `lapB (35/6) ≥ 73π/192` (the latter two involve `∫(1-v²)^{3/2} = 3π/16`) are the recursion
points left for a later prover.  Finally the reverse-Hölder constant `chiRatioBound` is bounded at
the five exponents used in the table.
-/

open MeasureTheory Real Filter Topology Set

@[expose] public section

namespace HarmonicMap

/-- Derivative identity for the antiderivative of `t^{-1/2}(1+t)^{-5/2}` (`main.tex` line 3496). -/
private theorem alg5 (t : ℝ) (ht : 0 < t) :
    2 * ((1/2) * t ^ ((1:ℝ)/2 - 1) * (1 + t) ^ (-(1:ℝ)/2)
        + t ^ ((1:ℝ)/2) * (1 * (-(1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2 - 1)))
      - (2/3) * (3 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 2
          * ((1/2) * t ^ ((1:ℝ)/2 - 1) * (1 + t) ^ (-(1:ℝ)/2)
            + t ^ ((1:ℝ)/2) * (1 * (-(1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2 - 1))))
    = t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(5:ℝ)/2) := by
  have ht1 : (0:ℝ) < 1 + t := by linarith
  set a := t ^ ((1:ℝ)/2) with ha
  set b := (1 + t) ^ ((1:ℝ)/2) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht _
  have hb0 : 0 < b := Real.rpow_pos_of_pos ht1 _
  have ha2 : a ^ 2 = t := by rw [ha, sq, ← Real.rpow_add ht]; norm_num
  have hb2 : b ^ 2 = 1 + t := by rw [hb, sq, ← Real.rpow_add ht1]; norm_num
  have e0 : t ^ (-(1:ℝ)/2) = a⁻¹ := by
    rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg ht.le, ha]
  have e1 : t ^ ((1:ℝ)/2 - 1) = a⁻¹ := by
    rw [show ((1:ℝ)/2 - 1) = -((1:ℝ)/2) by ring, Real.rpow_neg ht.le, ha]
  have e2 : (1 + t) ^ (-(1:ℝ)/2) = b⁻¹ := by
    rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg ht1.le, hb]
  have e3 : (1 + t) ^ (-(1:ℝ)/2 - 1) = b⁻¹ * (1 + t)⁻¹ := by
    rw [show (-(1:ℝ)/2 - 1) = -((1:ℝ)/2) + (-1) by ring, Real.rpow_add ht1, Real.rpow_neg ht1.le,
      hb]
    simp only [Real.rpow_neg_one]
  have e5 : (1 + t) ^ (-(5:ℝ)/2) = b⁻¹ * (1 + t)⁻¹ * (1 + t)⁻¹ := by
    rw [show (-(5:ℝ)/2) = -((1:ℝ)/2) + (-1) + (-1) by ring, Real.rpow_add ht1, Real.rpow_add ht1,
      Real.rpow_neg ht1.le, hb]
    simp only [Real.rpow_neg_one]
  rw [e1, e2, e3, e5, e0, ← hb2]
  have hrel : b ^ 2 - a ^ 2 = 1 := by rw [hb2, ha2]; ring
  have hane : a ≠ 0 := ha0.ne'
  have hbne : b ≠ 0 := hb0.ne'
  field_simp
  linear_combination (b ^ 2 - a ^ 2 + 1) * hrel

/-- Derivative identity for the antiderivative of `t^{-1/2}(1+t)^{-7/2}` (`main.tex` line 3496). -/
private theorem alg7 (t : ℝ) (ht : 0 < t) :
    2 * ((1/2) * t ^ ((1:ℝ)/2 - 1) * (1 + t) ^ (-(1:ℝ)/2)
        + t ^ ((1:ℝ)/2) * (1 * (-(1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2 - 1)))
      - (4/3) * (3 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 2
          * ((1/2) * t ^ ((1:ℝ)/2 - 1) * (1 + t) ^ (-(1:ℝ)/2)
            + t ^ ((1:ℝ)/2) * (1 * (-(1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2 - 1))))
      + (2/5) * (5 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 4
          * ((1/2) * t ^ ((1:ℝ)/2 - 1) * (1 + t) ^ (-(1:ℝ)/2)
            + t ^ ((1:ℝ)/2) * (1 * (-(1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2 - 1))))
    = t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(7:ℝ)/2) := by
  have ht1 : (0:ℝ) < 1 + t := by linarith
  set a := t ^ ((1:ℝ)/2) with ha
  set b := (1 + t) ^ ((1:ℝ)/2) with hb
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht _
  have hb0 : 0 < b := Real.rpow_pos_of_pos ht1 _
  have ha2 : a ^ 2 = t := by rw [ha, sq, ← Real.rpow_add ht]; norm_num
  have hb2 : b ^ 2 = 1 + t := by rw [hb, sq, ← Real.rpow_add ht1]; norm_num
  have e0 : t ^ (-(1:ℝ)/2) = a⁻¹ := by
    rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg ht.le, ha]
  have e1 : t ^ ((1:ℝ)/2 - 1) = a⁻¹ := by
    rw [show ((1:ℝ)/2 - 1) = -((1:ℝ)/2) by ring, Real.rpow_neg ht.le, ha]
  have e2 : (1 + t) ^ (-(1:ℝ)/2) = b⁻¹ := by
    rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg ht1.le, hb]
  have e3 : (1 + t) ^ (-(1:ℝ)/2 - 1) = b⁻¹ * (1 + t)⁻¹ := by
    rw [show (-(1:ℝ)/2 - 1) = -((1:ℝ)/2) + (-1) by ring, Real.rpow_add ht1, Real.rpow_neg ht1.le,
      hb]
    simp only [Real.rpow_neg_one]
  have e7 : (1 + t) ^ (-(7:ℝ)/2) = b⁻¹ * (1 + t)⁻¹ * (1 + t)⁻¹ * (1 + t)⁻¹ := by
    rw [show (-(7:ℝ)/2) = -((1:ℝ)/2) + (-1) + (-1) + (-1) by ring, Real.rpow_add ht1,
      Real.rpow_add ht1, Real.rpow_add ht1, Real.rpow_neg ht1.le, hb]
    simp only [Real.rpow_neg_one]
  rw [e1, e2, e3, e7, e0, ← hb2]
  have hrel : b ^ 2 - a ^ 2 = 1 := by rw [hb2, ha2]; ring
  have hane : a ≠ 0 := ha0.ne'
  have hbne : b ≠ 0 := hb0.ne'
  field_simp
  linear_combination 2 * ((b ^ 2 - a ^ 2) ^ 2 + (b ^ 2 - a ^ 2) + 1) * hrel

/-- The antiderivative `v = √(t/(1+t))` tends to `1` at infinity (`main.tex` line 3496). -/
private theorem v_tendsto :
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

/-- `lapB 5 = 4/3` (`main.tex` line 3496). -/
theorem lapB_five_eq : lapB 5 = 4 / 3 := by
  have hderiv : ∀ t ∈ Ioi (0:ℝ),
      HasDerivAt (fun t : ℝ => 2 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))
          - (2/3) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 3)
        (t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(5:ℝ)/2)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (0:ℝ) < 1 + t := by linarith
    have hvd : HasDerivAt (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))
        ((1/2) * t ^ ((1:ℝ)/2 - 1) * (1 + t) ^ (-(1:ℝ)/2)
          + t ^ ((1:ℝ)/2) * (1 * (-(1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).mul
        (HasDerivAt.rpow_const ((hasDerivAt_id t).const_add 1) (Or.inl ht1.ne'))
    have hgd := (hvd.const_mul 2).sub ((hvd.pow 3).const_mul (2/3))
    convert hgd using 1
    rw [← alg5 t ht0]
    push_cast
    ring
  have hcont : ContinuousWithinAt (fun t : ℝ => 2 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))
      - (2/3) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 3) (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    have hv : ContinuousAt (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) 0 :=
      (Real.continuousAt_rpow_const 0 ((1:ℝ)/2) (Or.inr (by norm_num))).mul
        (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by norm_num)))
    exact (hv.const_mul 2).sub ((hv.pow 3).const_mul (2/3))
  have hlim : Tendsto (fun t : ℝ => 2 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))
      - (2/3) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 3) atTop (𝓝 (4/3)) := by
    have hcm := (v_tendsto.const_mul 2).sub ((v_tendsto.pow 3).const_mul (2/3))
    convert hcm using 2
    norm_num
  have key := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun t ht => by have h : (0:ℝ) < t := ht; positivity) hlim
  rw [lapB, key]
  norm_num

/-- `lapB 7 = 16/15` (`main.tex` line 3496). -/
theorem lapB_seven_eq : lapB 7 = 16 / 15 := by
  have hderiv : ∀ t ∈ Ioi (0:ℝ),
      HasDerivAt (fun t : ℝ => 2 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))
          - ((4/3) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 3
            - (2/5) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 5))
        (t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(7:ℝ)/2)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (0:ℝ) < 1 + t := by linarith
    have hvd : HasDerivAt (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))
        ((1/2) * t ^ ((1:ℝ)/2 - 1) * (1 + t) ^ (-(1:ℝ)/2)
          + t ^ ((1:ℝ)/2) * (1 * (-(1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).mul
        (HasDerivAt.rpow_const ((hasDerivAt_id t).const_add 1) (Or.inl ht1.ne'))
    have hgd := (hvd.const_mul 2).sub
      (((hvd.pow 3).const_mul (4/3)).sub ((hvd.pow 5).const_mul (2/5)))
    convert hgd using 1
    rw [← alg7 t ht0]
    push_cast
    ring
  have hcont : ContinuousWithinAt (fun t : ℝ => 2 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))
      - ((4/3) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 3
        - (2/5) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 5)) (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    have hv : ContinuousAt (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) 0 :=
      (Real.continuousAt_rpow_const 0 ((1:ℝ)/2) (Or.inr (by norm_num))).mul
        (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by norm_num)))
    exact (hv.const_mul 2).sub
      (((hv.pow 3).const_mul (4/3)).sub ((hv.pow 5).const_mul (2/5)))
  have hlim : Tendsto (fun t : ℝ => 2 * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2))
      - ((4/3) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 3
        - (2/5) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(1:ℝ)/2)) ^ 5)) atTop (𝓝 (16/15)) := by
    have hcm := (v_tendsto.const_mul 2).sub
      (((v_tendsto.pow 3).const_mul (4/3)).sub ((v_tendsto.pow 5).const_mul (2/5)))
    convert hcm using 2
    norm_num
  have key := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun t ht => by have h : (0:ℝ) < t := ht; positivity) hlim
  rw [lapB, key]
  norm_num

/-! ### The five lower bounds used in the table -/

/-- Integrability of the `lapB m` integrand for `m ≥ 2`. -/
theorem lapB_integrableOn {m : ℝ} (hm : 2 ≤ m) :
    IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-m/2)) (Set.Ioi 0) := by
  have hc : (1:ℝ) ≤ m/2 := by linarith
  have h := sqrtinv_rpow_integrableOn hc
  have he : (fun t : ℝ => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-m/2))
      = (fun t : ℝ => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(m/2))) := by
    funext t; simp only [neg_div]
  rw [he]; exact h

/-- `lapB (140/47) ≥ 2`: since `140/47 ≤ 3`, `(1+t)^{-70/47} ≥ (1+t)^{-3/2}` and `lapB 3 = 2`
(`main.tex` line 3531). -/
theorem lapB_r1_ge : 2 ≤ lapB (140 / 47) := by
  have hmono : lapB 3 ≤ lapB (140 / 47) := by
    rw [lapB, lapB]
    refine setIntegral_mono_on lapB3_integrableOn (lapB_integrableOn (m := 140/47) (by norm_num))
      measurableSet_Ioi ?_
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (1:ℝ) ≤ 1 + t := by linarith
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.rpow_pos_of_pos ht0 _))
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  rw [lapB_three_eq] at hmono
  exact hmono

/-- `lapB 5 ≥ 4/3` (`main.tex` line 3496). -/
theorem lapB_five_ge : 4 / 3 ≤ lapB 5 := le_of_eq lapB_five_eq.symm

/-- `lapB (35/6) ≥ 73π/192` (`main.tex` line 3531).  Recursion point: `(1+t)^{1/12} ≥
1 + (1/12) t/(1+t)` gives `lapB (35/6) ≥ lapB 6 + (1/12)·π/16 = 3π/8 + π/192`. -/
theorem lapB_356_ge : 73 * π / 192 ≤ lapB (35 / 6) := by
  set L : ℝ → ℝ := fun t => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(6:ℝ)/2)
      + (1/12) * (t ^ ((1:ℝ)/2) * (1 + t) ^ (-(4:ℝ))) with hL
  have hLint : IntegrableOn L (Ioi 0) :=
    lapB6_integrableOn.add (lapB4_integrableOn.const_mul _)
  have hLval : ∫ t in Ioi (0:ℝ), L t = 3 * π / 8 + (1/12) * (π/16) := by
    rw [hL, integral_add lapB6_integrableOn (lapB4_integrableOn.const_mul _),
      integral_const_mul]
    congr 1
    · have h6 : lapB 6 = ∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(6:ℝ)/2) := by rw [lapB]
      rw [← h6, lapB_six_eq]
    · rw [lapB_four_moment]
  have hmono : (∫ t in Ioi (0:ℝ), L t) ≤ lapB (35 / 6) := by
    rw [lapB]
    refine setIntegral_mono_on hLint (lapB_integrableOn (m := 35/6) (by norm_num))
      measurableSet_Ioi ?_
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (0:ℝ) < 1 + t := by linarith
    have hbound := rpow_lower_356 t ht0
    have et : t ^ (-(1:ℝ)/2) * t = t ^ ((1:ℝ)/2) := by
      have h := (Real.rpow_add ht0 (-(1:ℝ)/2) 1).symm
      rw [Real.rpow_one] at h
      rw [h, show (-(1:ℝ)/2 + 1) = (1:ℝ)/2 by norm_num]
    have hLt : L t = t ^ (-(1:ℝ)/2) *
        ((1 + t) ^ (-(3:ℝ)) + (1/12) * (t * (1 + t) ^ (-(4:ℝ)))) := by
      simp only [hL]
      rw [show (-(6:ℝ)/2) = -(3:ℝ) by norm_num, ← et]; ring
    rw [hLt, show (-(35/6 : ℝ) / 2) = -(35:ℝ)/12 by norm_num]
    apply mul_le_mul_of_nonneg_left hbound (le_of_lt (Real.rpow_pos_of_pos ht0 _))
  have hsum : 3 * π / 8 + (1/12) * (π/16) = 73 * π / 192 := by ring
  rw [hLval, hsum] at hmono
  exact hmono

/-- `lapB 6 ≥ 3π/8` (`main.tex` line 3531).  Recursion point: `lapB 6 = 2 ∫₀¹ (1-v²)^{3/2} dv =
2 · 3π/16`. -/
theorem lapB_six_ge : 3 * π / 8 ≤ lapB 6 := le_of_eq lapB_six_eq.symm

/-- `lapB 7 ≥ 16/15` (`main.tex` line 3496). -/
theorem lapB_seven_ge : 16 / 15 ≤ lapB 7 := le_of_eq lapB_seven_eq.symm

/-! ### The reverse-Hölder constant at the five exponents -/

/-- `chiRatioBound (140/47) ≤ 3/2` (row 1; `B = lapB 3 = 2`). -/
theorem chiRatioBound_r1 : chiRatioBound (140 / 47) ≤ 3 / 2 :=
  chiRatioBound_le (by norm_num) (by norm_num) lapB_r1_ge (by norm_num)

/-- `chiRatioBound 5 ≤ 192/175` (row 2; `B = lapB 5 = 4/3`). -/
theorem chiRatioBound_r2 : chiRatioBound 5 ≤ 192 / 175 :=
  chiRatioBound_le (by norm_num) (by norm_num) lapB_five_ge (by norm_num)

/-- `chiRatioBound (35/6) ≤ 1.0699` (rows 3, 4; `B = 73π/192`, uses `π > 3.141592`). -/
theorem chiRatioBound_r34 : chiRatioBound (35 / 6) ≤ 1.0699 := by
  refine chiRatioBound_le (by norm_num) (by positivity) lapB_356_ge ?_
  nlinarith [Real.pi_gt_d6, Real.pi_pos]

/-- `chiRatioBound 6 ≤ 1.055` (row 5; `B = 3π/8`, uses `π > 3.1415`). -/
theorem chiRatioBound_r5 : chiRatioBound 6 ≤ 1.055 := by
  refine chiRatioBound_le (by norm_num) (by positivity) lapB_six_ge ?_
  nlinarith [Real.pi_gt_d4, Real.pi_pos]

/-- `chiRatioBound 7 ≤ 36/35` (rows 5, 6; `B = lapB 7 = 16/15`). -/
theorem chiRatioBound_r6 : chiRatioBound 7 ≤ 36 / 35 :=
  chiRatioBound_le (by norm_num) (by norm_num) lapB_seven_ge (by norm_num)

end HarmonicMap
