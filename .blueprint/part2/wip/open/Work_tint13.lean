module

public import P2.Work_pint

/-!
# II.C.1: the `(1+rt)^{-13/2}` and `(1+rt)^{-11/2}` moment integrals

`main.tex` lines 3510–3516.  `∫₀^∞ (1+rt)^{-13/2} dt = 2/(11r)` and the integrability of
`(1+μt)^{-11/2}`, `(1+μt)^{-13/2}`, `t(1+μt)^{-11/2}`, `t²(1+μt)^{-13/2}` on `(0,∞)`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `∫₀^∞ (1 + r t)^{-13/2} dt = 2/(11 r)`. -/
theorem tInt13 {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0:ℝ), (1 + r * t) ^ (-(13:ℝ)/2) = 2 / (11 * r) := by
  set A : ℝ → ℝ := fun t => -(2 / (11 * r)) * (1 + r * t) ^ (-(11:ℝ)/2) with hA
  have hderiv : ∀ t ∈ Ioi (0:ℝ), HasDerivAt A ((1 + r * t) ^ (-(13:ℝ)/2)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (0:ℝ) < 1 + r * t := by nlinarith [mul_pos hr ht0]
    have hb : HasDerivAt (fun t : ℝ => (1 + r * t) ^ (-(11:ℝ)/2))
        (r * 1 * (-(11:ℝ)/2) * (1 + r * t) ^ (-(11:ℝ)/2 - 1)) t :=
      ((HasDerivAt.const_mul r (hasDerivAt_id t)).const_add 1).rpow_const (Or.inl ht1.ne')
    have h := hb.const_mul (-(2 / (11 * r)))
    convert h using 1
    rw [show (-(11:ℝ)/2 - 1) = -(13:ℝ)/2 by ring]
    field_simp
  have hcont : ContinuousWithinAt A (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    rw [hA]
    exact (ContinuousAt.rpow_const (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (Or.inl (by norm_num))).const_mul _
  have hlim : Tendsto A atTop (𝓝 0) := by
    have := (one_add_mul_rpow_neg_tendsto hr (show (0:ℝ) < 11/2 by norm_num)).const_mul
      (-(2 / (11 * r)))
    rw [mul_zero] at this
    refine this.congr (fun t => ?_)
    rw [hA]; norm_num
  have key := integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun t ht => (Real.rpow_pos_of_pos
      (by have ht0 : (0:ℝ) < t := ht; nlinarith [mul_pos hr ht0]) _).le) hlim
  rw [key, hA]; norm_num

/-- `(1+μt)^{-p}` is integrable on `(0,∞)` for `μ > 0` and `3/2 ≤ p`. -/
theorem integrable_rpowP {μ p : ℝ} (hμ : 0 < μ) (hp : 3 / 2 ≤ p) :
    IntegrableOn (fun t => (1 + μ * t) ^ (-p)) (Ioi 0) := by
  refine (integrable_decay32 hμ).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.rpow_const
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) ?_)
      measurableSet_Ioi
    intro t ht; exact Or.inl (by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)] : _ ≠ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hMt : (1:ℝ) ≤ 1 + μ * t := by nlinarith [mul_pos hμ ht0]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show (-(3:ℝ)/2) = -(3/2) by ring]
    exact Real.rpow_le_rpow_of_exponent_le hMt (by linarith)

/-- `t (1+μt)^{-11/2}` is integrable on `(0,∞)`. -/
theorem integrable_tA11 {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t => t * (1 + μ * t) ^ (-(11:ℝ)/2)) (Ioi 0) := by
  refine ((integrable_P hμ).const_mul (1 / μ)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul continuousOn_id
      (ContinuousOn.rpow_const
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) ?_))
      measurableSet_Ioi
    intro t ht; exact Or.inl (by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)] : _ ≠ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hMpos : (0:ℝ) < 1 + μ * t := by nlinarith [mul_pos hμ ht0]
    have hA9 : (0:ℝ) ≤ (1 + μ * t) ^ (-(9:ℝ)/2) := Real.rpow_nonneg hMpos.le _
    have h11 : (1 + μ * t) ^ (-(11:ℝ)/2) = (1 + μ * t) ^ (-(9:ℝ)/2) * (1 + μ * t)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hMpos]; norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0.le (Real.rpow_nonneg hMpos.le _)), h11]
    have hkey : t * (1 + μ * t)⁻¹ ≤ 1 / μ := by
      rw [mul_inv_le_iff₀ hMpos, div_mul_eq_mul_div, le_div_iff₀ hμ]; nlinarith [mul_pos hμ ht0]
    calc t * ((1 + μ * t) ^ (-(9:ℝ)/2) * (1 + μ * t)⁻¹)
        = (t * (1 + μ * t)⁻¹) * (1 + μ * t) ^ (-(9:ℝ)/2) := by ring
      _ ≤ (1 / μ) * (1 + μ * t) ^ (-(9:ℝ)/2) := mul_le_mul_of_nonneg_right hkey hA9

/-- `t² (1+μt)^{-13/2}` is integrable on `(0,∞)`. -/
theorem integrable_t2A13 {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t => t ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2)) (Ioi 0) := by
  refine ((integrable_P hμ).const_mul (1 / μ ^ 2)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul (continuousOn_id.pow 2)
      (ContinuousOn.rpow_const
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) ?_))
      measurableSet_Ioi
    intro t ht; exact Or.inl (by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)] : _ ≠ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hMpos : (0:ℝ) < 1 + μ * t := by nlinarith [mul_pos hμ ht0]
    have hA9 : (0:ℝ) ≤ (1 + μ * t) ^ (-(9:ℝ)/2) := Real.rpow_nonneg hMpos.le _
    have h13 : (1 + μ * t) ^ (-(13:ℝ)/2) = (1 + μ * t) ^ (-(9:ℝ)/2) * ((1 + μ * t) ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast (1 + μ * t) 2, ← Real.rpow_neg hMpos.le, ← Real.rpow_add hMpos]
      norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hMpos.le _)),
      h13]
    have hkey : t ^ 2 * ((1 + μ * t) ^ 2)⁻¹ ≤ 1 / μ ^ 2 := by
      rw [mul_inv_le_iff₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_pos hμ ht0, sq_nonneg (μ * t)]
    calc t ^ 2 * ((1 + μ * t) ^ (-(9:ℝ)/2) * ((1 + μ * t) ^ 2)⁻¹)
        = (t ^ 2 * ((1 + μ * t) ^ 2)⁻¹) * (1 + μ * t) ^ (-(9:ℝ)/2) := by ring
      _ ≤ (1 / μ ^ 2) * (1 + μ * t) ^ (-(9:ℝ)/2) := mul_le_mul_of_nonneg_right hkey hA9


/-- `(1+μt)^{-11/2}` is integrable on `(0,∞)`. -/
theorem integrable_A11 {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t => (1 + μ * t) ^ (-(11:ℝ)/2)) (Ioi 0) := by
  refine (integrable_decay32 hμ).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.rpow_const
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) ?_)
      measurableSet_Ioi
    intro t ht; exact Or.inl (by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)] : _ ≠ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hMt : (1:ℝ) ≤ 1 + μ * t := by nlinarith [mul_pos hμ ht0]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hMt (by norm_num)

/-- `(1+μt)^{-13/2}` is integrable on `(0,∞)`. -/
theorem integrable_A13 {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t => (1 + μ * t) ^ (-(13:ℝ)/2)) (Ioi 0) := by
  refine (integrable_decay32 hμ).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.rpow_const
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) ?_)
      measurableSet_Ioi
    intro t ht; exact Or.inl (by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)] : _ ≠ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hMt : (1:ℝ) ≤ 1 + μ * t := by nlinarith [mul_pos hμ ht0]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hMt (by norm_num)

/-- `∫₀^∞ t (1+μt)^{-11/2} dt = 4/(63 μ²)`. -/
theorem intTA11 {μ : ℝ} (hμ : 0 < μ) :
    (∫ t in Ioi (0:ℝ), t * (1 + μ * t) ^ (-(11:ℝ)/2)) = 4 / (63 * μ ^ 2) := by
  have hpt : ∀ t ∈ Ioi (0:ℝ), t * (1 + μ * t) ^ (-(11:ℝ)/2)
      = (1 / μ) * ((1 + μ * t) ^ (-(9:ℝ)/2) - (1 + μ * t) ^ (-(11:ℝ)/2)) := by
    intro t ht
    have hMpos : (0:ℝ) < 1 + μ * t := by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)]
    have e9 : (1 + μ * t) ^ (-(9:ℝ)/2) = (1 + μ * t) * (1 + μ * t) ^ (-(11:ℝ)/2) := by
      rw [show -(9:ℝ)/2 = 1 + -(11:ℝ)/2 by ring, Real.rpow_add hMpos, Real.rpow_one]
    rw [e9]; field_simp; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_sub (integrable_P hμ) (integrable_A11 hμ), tInt9 hμ, tInt11 hμ]
  field_simp; ring

/-- `∫₀^∞ t² (1+μt)^{-13/2} dt = 16/(693 μ³)`. -/
theorem intT2A13 {μ : ℝ} (hμ : 0 < μ) :
    (∫ t in Ioi (0:ℝ), t ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2)) = 16 / (693 * μ ^ 3) := by
  have hpt : ∀ t ∈ Ioi (0:ℝ), t ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2)
      = (1 / μ ^ 2) * ((1 + μ * t) ^ (-(9:ℝ)/2) - 2 * (1 + μ * t) ^ (-(11:ℝ)/2)
        + (1 + μ * t) ^ (-(13:ℝ)/2)) := by
    intro t ht
    have hMpos : (0:ℝ) < 1 + μ * t := by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)]
    have e9 : (1 + μ * t) ^ (-(9:ℝ)/2) = (1 + μ * t) ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2) := by
      rw [← Real.rpow_natCast (1 + μ * t) 2, ← Real.rpow_add hMpos]; norm_num
    have e11 : (1 + μ * t) ^ (-(11:ℝ)/2) = (1 + μ * t) * (1 + μ * t) ^ (-(13:ℝ)/2) := by
      rw [show -(11:ℝ)/2 = 1 + -(13:ℝ)/2 by ring, Real.rpow_add hMpos, Real.rpow_one]
    rw [e9, e11]; field_simp; ring
  have hsub : IntegrableOn (fun t => (1 + μ * t) ^ (-(9:ℝ)/2)
      - 2 * (1 + μ * t) ^ (-(11:ℝ)/2)) (Ioi 0) :=
    (integrable_P hμ).sub ((integrable_A11 hμ).const_mul 2)
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_add hsub (integrable_A13 hμ),
    integral_sub (integrable_P hμ) ((integrable_A11 hμ).const_mul 2), integral_const_mul,
    tInt9 hμ, tInt11 hμ, tInt13 hμ]
  field_simp; ring

end HarmonicMap
