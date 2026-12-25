module

public import HarmonicMap.SixSphere.LengthBeta
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# One-dimensional integrals in the Laplace variable

`main.tex` lines 3493–3516.  The scaling integrals `∫₀^∞ (1+rt)^{-9/2} dt = 2/(7r)`,
`∫₀^∞ t^{-1/2}(1+rt)^{-9/2} dt = (32/35) r^{-1/2}` and
`∫₀^∞ (1+rt)^{-11/2} dt = 2/(9r)` for `r > 0`,
evaluated from explicit antiderivatives, and the Beta value `lapB 9 = 32/35` obtained from `lapB 7`
by integration by parts.
-/

open MeasureTheory Real Filter Topology Set

@[expose] public section

namespace HarmonicMap

/-- `(1 + r t)^{-c} → 0` at infinity, for `r, c > 0`. -/
theorem one_add_mul_rpow_neg_tendsto {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    Tendsto (fun t : ℝ => (1 + r * t) ^ (-c)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hc).comp
    (tendsto_atTop_add_const_left atTop 1 ((tendsto_id).const_mul_atTop hr))

/-- `∫₀^∞ (1 + r t)^{-9/2} dt = 2/(7r)`. -/
theorem tInt9 {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0:ℝ), (1 + r * t) ^ (-(9:ℝ)/2) = 2 / (7 * r) := by
  set A : ℝ → ℝ := fun t => -(2 / (7 * r)) * (1 + r * t) ^ (-(7:ℝ)/2) with hA
  have hderiv : ∀ t ∈ Ioi (0:ℝ), HasDerivAt A ((1 + r * t) ^ (-(9:ℝ)/2)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (0:ℝ) < 1 + r * t := by nlinarith [mul_pos hr ht0]
    have hb : HasDerivAt (fun t : ℝ => (1 + r * t) ^ (-(7:ℝ)/2))
        (r * 1 * (-(7:ℝ)/2) * (1 + r * t) ^ (-(7:ℝ)/2 - 1)) t :=
      ((HasDerivAt.const_mul r (hasDerivAt_id t)).const_add 1).rpow_const (Or.inl ht1.ne')
    have h := hb.const_mul (-(2 / (7 * r)))
    convert h using 1
    rw [show (-(7:ℝ)/2 - 1) = -(9:ℝ)/2 by ring]
    field_simp
  have hcont : ContinuousWithinAt A (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    rw [hA]
    exact (ContinuousAt.rpow_const (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (Or.inl (by norm_num))).const_mul _
  have hlim : Tendsto A atTop (𝓝 0) := by
    have := (one_add_mul_rpow_neg_tendsto hr (show (0:ℝ) < 7/2 by norm_num)).const_mul
      (-(2 / (7 * r)))
    rw [mul_zero] at this
    refine this.congr (fun t => ?_)
    rw [hA]; norm_num
  have key := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun t ht =>
      (Real.rpow_pos_of_pos (by have ht0 : (0:ℝ) < t := ht; nlinarith [mul_pos hr ht0]) _).le)
    hlim
  rw [key, hA]; norm_num

/-- `∫₀^∞ (1 + r t)^{-11/2} dt = 2/(9r)`. -/
theorem tInt11 {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0:ℝ), (1 + r * t) ^ (-(11:ℝ)/2) = 2 / (9 * r) := by
  set A : ℝ → ℝ := fun t => -(2 / (9 * r)) * (1 + r * t) ^ (-(9:ℝ)/2) with hA
  have hderiv : ∀ t ∈ Ioi (0:ℝ), HasDerivAt A ((1 + r * t) ^ (-(11:ℝ)/2)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (0:ℝ) < 1 + r * t := by nlinarith [mul_pos hr ht0]
    have hb : HasDerivAt (fun t : ℝ => (1 + r * t) ^ (-(9:ℝ)/2))
        (r * 1 * (-(9:ℝ)/2) * (1 + r * t) ^ (-(9:ℝ)/2 - 1)) t :=
      ((HasDerivAt.const_mul r (hasDerivAt_id t)).const_add 1).rpow_const (Or.inl ht1.ne')
    have h := hb.const_mul (-(2 / (9 * r)))
    convert h using 1
    rw [show (-(9:ℝ)/2 - 1) = -(11:ℝ)/2 by ring]
    field_simp
  have hcont : ContinuousWithinAt A (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    rw [hA]
    exact (ContinuousAt.rpow_const (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (Or.inl (by norm_num))).const_mul _
  have hlim : Tendsto A atTop (𝓝 0) := by
    have := (one_add_mul_rpow_neg_tendsto hr (show (0:ℝ) < 9/2 by norm_num)).const_mul
      (-(2 / (9 * r)))
    rw [mul_zero] at this
    refine this.congr (fun t => ?_)
    rw [hA]; norm_num
  have key := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun t ht =>
      (Real.rpow_pos_of_pos (by have ht0 : (0:ℝ) < t := ht; nlinarith [mul_pos hr ht0]) _).le)
    hlim
  rw [key, hA]; norm_num

/-- `lapB 9 = 32/35`, via the Beta recurrence `lapB 9 = (6/7) lapB 7` (boundary integration by
parts of `t^{1/2}(1+t)^{-7/2}`). -/
theorem lapB_nine_eq : lapB 9 = 32 / 35 := by
  set f7 : ℝ → ℝ := fun t => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(7:ℝ)/2) with hf7
  set f9 : ℝ → ℝ := fun t => t ^ (-(1:ℝ)/2) * (1 + t) ^ (-(9:ℝ)/2) with hf9
  set h9 : ℝ → ℝ := fun t => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(9:ℝ)/2) with hh9
  have hf7int : IntegrableOn f7 (Ioi 0) := by
    have := lapB_integrableOn (m := 7) (by norm_num)
    simpa [hf7] using this
  have hf9int : IntegrableOn f9 (Ioi 0) := by
    have := lapB_integrableOn (m := 9) (by norm_num)
    simpa [hf9] using this
  have hh9pt : ∀ t ∈ Ioi (0:ℝ), h9 t = f7 t - f9 t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (0:ℝ) < 1 + t := by linarith
    simp only [hh9, hf7, hf9]
    have et : t ^ ((1:ℝ)/2) = t ^ (-(1:ℝ)/2) * t := by
      have h := (Real.rpow_add ht0 (-(1:ℝ)/2) 1).symm
      rw [Real.rpow_one] at h
      rw [h, show (-(1:ℝ)/2 + 1) = (1:ℝ)/2 by norm_num]
    have e79 : (1 + t) ^ (-(7:ℝ)/2) = (1 + t) * (1 + t) ^ (-(9:ℝ)/2) := by
      rw [show (-(7:ℝ)/2) = 1 + (-(9:ℝ)/2) by ring, Real.rpow_add ht1, Real.rpow_one]
    rw [e79, et]; ring
  have hh9int : IntegrableOn h9 (Ioi 0) := by
    refine (hf7int.sub hf9int).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hh9pt t ht).symm
  have hJ : ∫ t in Ioi (0:ℝ), h9 t = lapB 7 - lapB 9 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hh9pt, integral_sub hf7int hf9int]
    rfl
  -- boundary: ∫ (1/2) f7 - (7/2) h9 = 0
  have hbd : ∫ t in Ioi (0:ℝ), ((1/2) * f7 t - (7/2) * h9 t) = 0 := by
    have hderiv : ∀ t ∈ Ioi (0:ℝ),
        HasDerivAt (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(7:ℝ)/2))
          ((1/2) * f7 t - (7/2) * h9 t) t := by
      intro t ht
      have ht0 : (0:ℝ) < t := ht
      have ht1 : (0:ℝ) < 1 + t := by linarith
      have hvd : HasDerivAt (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(7:ℝ)/2))
          ((1/2) * t ^ ((1:ℝ)/2 - 1) * (1 + t) ^ (-(7:ℝ)/2)
            + t ^ ((1:ℝ)/2) * (1 * (-(7:ℝ)/2) * (1 + t) ^ (-(7:ℝ)/2 - 1))) t :=
        (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).mul
          (HasDerivAt.rpow_const ((hasDerivAt_id t).const_add 1) (Or.inl ht1.ne'))
      convert hvd using 1
      simp only [hf7, hh9]
      have e1 : t ^ ((1:ℝ)/2 - 1) = t ^ (-(1:ℝ)/2) := by
        rw [show ((1:ℝ)/2 - 1) = -(1:ℝ)/2 by ring]
      have e2 : (1 + t) ^ (-(7:ℝ)/2 - 1) = (1 + t) ^ (-(9:ℝ)/2) := by
        rw [show (-(7:ℝ)/2 - 1) = -(9:ℝ)/2 by ring]
      rw [e1, e2]; ring
    have hcont : ContinuousWithinAt
        (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(7:ℝ)/2)) (Ici 0) 0 := by
      apply ContinuousAt.continuousWithinAt
      exact (Real.continuousAt_rpow_const 0 ((1:ℝ)/2) (Or.inr (by norm_num))).mul
        (ContinuousAt.rpow_const (continuousAt_const.add continuousAt_id) (Or.inl (by norm_num)))
    have hgtend : Tendsto (fun t : ℝ => t ^ ((1:ℝ)/2) * (1 + t) ^ (-(7:ℝ)/2)) atTop (𝓝 0) := by
      have := sqrt_mul_rpow_neg_tendsto (c := 3) (by norm_num)
      refine Tendsto.congr' ?_ this; filter_upwards with t; norm_num
    have hgdint : IntegrableOn (fun t => (1/2) * f7 t - (7/2) * h9 t) (Ioi 0) :=
      (hf7int.const_mul (1/2)).sub (hh9int.const_mul (7/2))
    have key := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hgdint hgtend
    simpa using key
  rw [integral_sub ((hf7int.const_mul (1/2))) ((hh9int.const_mul (7/2))),
    integral_const_mul, integral_const_mul, hJ] at hbd
  have h7 : (∫ t in Ioi (0:ℝ), f7 t) = lapB 7 := rfl
  rw [h7, lapB_seven_eq] at hbd
  linarith [hbd]

/-- `∫₀^∞ t^{-1/2}(1+rt)^{-9/2} dt = (32/35) r^{-1/2}`. -/
theorem tIntHalf9 {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (1 + r * t) ^ (-(9:ℝ)/2) = 32 / 35 * r ^ (-(1:ℝ)/2) := by
  have hg : (∫ t in Ioi (0:ℝ), (r * t) ^ (-(1:ℝ)/2) * (1 + r * t) ^ (-(9:ℝ)/2))
      = r⁻¹ • lapB 9 := by
    have h := integral_comp_mul_left_Ioi
      (fun u => u ^ (-(1:ℝ)/2) * (1 + u) ^ (-(9:ℝ)/2)) 0 hr
    rw [mul_zero] at h
    rw [lapB]
    exact h
  have hpt : ∀ t ∈ Ioi (0:ℝ), (r * t) ^ (-(1:ℝ)/2) * (1 + r * t) ^ (-(9:ℝ)/2)
      = r ^ (-(1:ℝ)/2) * (t ^ (-(1:ℝ)/2) * (1 + r * t) ^ (-(9:ℝ)/2)) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    rw [Real.mul_rpow hr.le ht0.le]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul, lapB_nine_eq] at hg
  set C := ∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (1 + r * t) ^ (-(9:ℝ)/2) with hC
  have hrne : r ^ (-(1:ℝ)/2) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  have hrinv : r⁻¹ = r ^ (-(1:ℝ)/2) * r ^ (-(1:ℝ)/2) := by
    rw [← Real.rpow_add hr]
    rw [show (-(1:ℝ)/2 + -(1:ℝ)/2) = -(1:ℝ) by ring, Real.rpow_neg_one]
  rw [smul_eq_mul, hrinv] at hg
  -- hg : r^{-1/2} * C = r^{-1/2} * r^{-1/2} * (32/35)
  have : r ^ (-(1:ℝ)/2) * C = r ^ (-(1:ℝ)/2) * (r ^ (-(1:ℝ)/2) * (32/35)) := by
    rw [hg]; ring
  have hCeq := mul_left_cancel₀ hrne this
  rw [hCeq]; ring

end HarmonicMap
