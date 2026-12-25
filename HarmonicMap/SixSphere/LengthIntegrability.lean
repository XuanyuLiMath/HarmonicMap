module

public import HarmonicMap.SixSphere.PowerDecay
public import HarmonicMap.SixSphere.LengthTIntegral

/-!
# Integrability of the Laplace-kernel moments

`main.tex` lines 3510–3516.  Since at least three of the `x_i` are positive when `d ≤ 1.35`, the
kernel `J(t) = (∏_k(1+x_k t))^{-1/2}` decays like `(1+t)^{-3/2}`, so `Z_i = J/(1+x_i t)`,
`t^{-1/2} Z_i`, `J/(1+x_i t)²` and `J/((1+x_i t)(1+x_j t))` are integrable on `(0,∞)`; the integrals
of `(1+μ t)^{-9/2}` against rational functions that the Chebyshev step uses are also here.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

/-- `(1 + δ t)^{-3/2}` is integrable on `(0,∞)` for `δ > 0`. -/
theorem integrable_decay32 {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => (1 + δ * t) ^ (-(3:ℝ)/2)) (Ioi 0) := by
  have hderiv : ∀ t ∈ Ioi (0:ℝ),
      HasDerivAt (fun t : ℝ => -(2 / δ) * (1 + δ * t) ^ (-(1:ℝ)/2))
        ((1 + δ * t) ^ (-(3:ℝ)/2)) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have ht1 : (0:ℝ) < 1 + δ * t := by nlinarith [mul_pos hδ ht0]
    have hb : HasDerivAt (fun t : ℝ => (1 + δ * t) ^ (-(1:ℝ)/2))
        (δ * 1 * (-(1:ℝ)/2) * (1 + δ * t) ^ (-(1:ℝ)/2 - 1)) t :=
      ((HasDerivAt.const_mul δ (hasDerivAt_id t)).const_add 1).rpow_const (Or.inl ht1.ne')
    have h := hb.const_mul (-(2 / δ))
    convert h using 1
    rw [show (-(1:ℝ)/2 - 1) = -(3:ℝ)/2 by ring]
    field_simp
  have hcont : ContinuousWithinAt (fun t : ℝ => -(2 / δ) * (1 + δ * t) ^ (-(1:ℝ)/2)) (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    exact (ContinuousAt.rpow_const (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (Or.inl (by norm_num))).const_mul _
  have hlim : Tendsto (fun t : ℝ => -(2 / δ) * (1 + δ * t) ^ (-(1:ℝ)/2)) atTop (𝓝 0) := by
    have := (one_add_mul_rpow_neg_tendsto hδ (show (0:ℝ) < 1/2 by norm_num)).const_mul (-(2 / δ))
    rw [mul_zero] at this
    refine this.congr (fun t => ?_); norm_num
  have hnn : ∀ t ∈ Ioi (0:ℝ), 0 ≤ (1 + δ * t) ^ (-(3:ℝ)/2) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    exact (Real.rpow_pos_of_pos (by nlinarith [mul_pos hδ ht0]) _).le
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv hnn hlim

/-- `t^{-1/2}(1 + δ t)^{-3/2}` is integrable on `(0,∞)` for `δ > 0`. -/
theorem integrable_sqrtinv_decay32 {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ => t ^ (-(1:ℝ)/2) * (1 + δ * t) ^ (-(3:ℝ)/2)) (Ioi 0) := by
  have hg : IntegrableOn (fun u : ℝ => u ^ (-(1:ℝ)/2) * (1 + u) ^ (-(3:ℝ)/2)) (Ioi 0) := by
    have := sqrtinv_rpow_integrableOn (c := 3/2) (by norm_num)
    refine this.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    simp only [neg_div]
  have hgδ : IntegrableOn (fun t : ℝ => (δ * t) ^ (-(1:ℝ)/2) * (1 + δ * t) ^ (-(3:ℝ)/2)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ => u ^ (-(1:ℝ)/2) * (1 + u) ^ (-(3:ℝ)/2)) 0 hδ).mpr (by rw [mul_zero]; exact hg)
  have hδ12 : (0:ℝ) < δ ^ (-(1:ℝ)/2) := Real.rpow_pos_of_pos hδ _
  refine (hgδ.const_mul (δ ^ ((1:ℝ)/2))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0:ℝ) < t := ht
  rw [Real.mul_rpow hδ.le ht0.le]
  rw [show δ ^ ((1:ℝ)/2) * (δ ^ (-(1:ℝ)/2) * t ^ (-(1:ℝ)/2) * (1 + δ * t) ^ (-(3:ℝ)/2))
      = (δ ^ ((1:ℝ)/2) * δ ^ (-(1:ℝ)/2)) * (t ^ (-(1:ℝ)/2) * (1 + δ * t) ^ (-(3:ℝ)/2)) by ring,
    ← Real.rpow_add hδ]
  norm_num

/-- `P` is continuous. -/
theorem continuous_prodKernel (x : Fin 7 → ℝ) : Continuous (prodKernel x) := by
  change Continuous (fun t => ∏ k, (1 + x k * t)); fun_prop

/-- `J` is continuous on `(0,∞)`. -/
theorem continuousOn_jKer (hx : ∀ k, 0 ≤ x k) : ContinuousOn (jKer x) (Ioi 0) := by
  have hsqrt : ContinuousOn (fun t => Real.sqrt (prodKernel x t)) (Ioi 0) :=
    (Real.continuous_sqrt.comp (continuous_prodKernel x)).continuousOn
  refine hsqrt.inv₀ (fun t ht => ?_)
  exact (Real.sqrt_pos.mpr (prodKernel_pos hx (le_of_lt ht))).ne'

/-- `0 ≤ J(t)`. -/
theorem jKer_nonneg (x : Fin 7 → ℝ) (t : ℝ) : 0 ≤ jKer x t := by
  rw [jKer]; positivity

/-- `J(t)/(1 + x_i t)` is integrable on `(0,∞)`. -/
theorem integrable_jKerDiv1 (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35)
    (i : Fin 7) : IntegrableOn (fun t => jKer x t / (1 + x i * t)) (Ioi 0) := by
  obtain ⟨δ, hδpos, hbound⟩ := exists_jKer_decay hx hsum hd
  have hden : ContinuousOn (fun t : ℝ => 1 + x i * t) (Ioi 0) :=
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
  refine (integrable_decay32 hδpos).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable
      (ContinuousOn.div (continuousOn_jKer hx) hden ?_) measurableSet_Ioi
    intro t ht; have ht0 : (0:ℝ) < t := ht
    exact (by nlinarith [mul_nonneg (hx i) ht0.le] : (0:ℝ) < 1 + x i * t).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hd1 : (1:ℝ) ≤ 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0.le]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (jKer_nonneg x t) (by linarith))]
    exact le_trans (div_le_self (jKer_nonneg x t) hd1) (hbound t ht0.le)

/-- `t^{-1/2} J(t)/(1 + x_i t)` is integrable on `(0,∞)`. -/
theorem integrable_jKerSqrtDiv1 (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35)
    (i : Fin 7) :
    IntegrableOn (fun t => t ^ (-(1:ℝ)/2) * (jKer x t / (1 + x i * t))) (Ioi 0) := by
  obtain ⟨δ, hδpos, hbound⟩ := exists_jKer_decay hx hsum hd
  refine (integrable_sqrtinv_decay32 hδpos).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (ContinuousOn.div
      (continuousOn_jKer hx)
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
      ?_)) measurableSet_Ioi
    · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht))
    · intro t ht; have ht0 : (0:ℝ) < t := ht
      exact (by nlinarith [mul_nonneg (hx i) ht0.le] : (0:ℝ) < 1 + x i * t).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hd1 : (1:ℝ) ≤ 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0.le]
    have ht12 : 0 ≤ t ^ (-(1:ℝ)/2) := (Real.rpow_pos_of_pos ht0 _).le
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht12 (div_nonneg (jKer_nonneg x t) (by linarith)))]
    apply mul_le_mul_of_nonneg_left _ ht12
    exact le_trans (div_le_self (jKer_nonneg x t) hd1) (hbound t ht0.le)

/-- `J(t)/((1 + x_i t)(1 + x_j t))` is integrable on `(0,∞)`. -/
theorem integrable_jKerDiv2 (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35)
    (i j : Fin 7) :
    IntegrableOn (fun t => jKer x t / ((1 + x i * t) * (1 + x j * t))) (Ioi 0) := by
  obtain ⟨δ, hδpos, hbound⟩ := exists_jKer_decay hx hsum hd
  refine (integrable_decay32 hδpos).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.div (continuousOn_jKer hx) ?_ ?_)
      measurableSet_Ioi
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).mul
        (continuous_const.add (continuous_const.mul continuous_id))).continuousOn
    · intro t ht; have ht0 : (0:ℝ) < t := ht
      have hi : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0.le]
      have hj : (0:ℝ) < 1 + x j * t := by nlinarith [mul_nonneg (hx j) ht0.le]
      positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hi : (1:ℝ) ≤ 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0.le]
    have hj : (1:ℝ) ≤ 1 + x j * t := by nlinarith [mul_nonneg (hx j) ht0.le]
    have hprod : (1:ℝ) ≤ (1 + x i * t) * (1 + x j * t) := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (jKer_nonneg x t) (by nlinarith))]
    exact le_trans (div_le_self (jKer_nonneg x t) hprod) (hbound t ht0.le)

/-- `J(t)/(1 + x_i t)²` is integrable on `(0,∞)`. -/
theorem integrable_jKerDiag (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35)
    (i : Fin 7) : IntegrableOn (fun t => jKer x t / (1 + x i * t) ^ 2) (Ioi 0) := by
  obtain ⟨δ, hδpos, hbound⟩ := exists_jKer_decay hx hsum hd
  refine (integrable_decay32 hδpos).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.div (continuousOn_jKer hx) ?_ ?_)
      measurableSet_Ioi
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).continuousOn
    · intro t ht; have ht0 : (0:ℝ) < t := ht
      have hi : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0.le]
      positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hi : (1:ℝ) ≤ 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0.le]
    have hsq : (1:ℝ) ≤ (1 + x i * t) ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (jKer_nonneg x t) (by nlinarith))]
    exact le_trans (div_le_self (jKer_nonneg x t) hsq) (hbound t ht0.le)

/-- `(1+μt)^{-9/2}` is integrable on `(0,∞)` for `μ > 0`. -/
theorem integrable_P {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t => (1 + μ * t) ^ (-(9:ℝ)/2)) (Ioi 0) := by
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

/-- `(1+x_i t)⁻¹ (1+μt)^{-9/2}` is integrable on `(0,∞)`. -/
theorem integrable_hP (i : Fin 7) {μ : ℝ} (hμ : 0 < μ) (hxi : 0 ≤ x i) :
    IntegrableOn (fun t => (1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2)) (Ioi 0) := by
  refine (integrable_P hμ).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ (ContinuousOn.rpow_const
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) ?_))
      measurableSet_Ioi
    · refine ContinuousOn.inv₀
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn ?_
      intro t ht
      exact ne_of_gt (by have ht0 : (0:ℝ) < t := ht; nlinarith [mul_nonneg hxi ht0.le])
    · intro t ht; exact Or.inl (by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)] : _ ≠ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hxe : (1:ℝ) ≤ 1 + x i * t := by nlinarith [mul_nonneg hxi ht0.le]
    have hPnn : (0:ℝ) ≤ (1 + μ * t) ^ (-(9:ℝ)/2) :=
      Real.rpow_nonneg (by nlinarith [mul_pos hμ ht0]) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hPnn)]
    have hinv : (1 + x i * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hxe
    calc (1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2)
        ≤ 1 * (1 + μ * t) ^ (-(9:ℝ)/2) := mul_le_mul_of_nonneg_right hinv hPnn
      _ = (1 + μ * t) ^ (-(9:ℝ)/2) := one_mul _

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

/-- **Q–bound** (`main.tex` line 3516): `∫ (1+x_i t)⁻¹ P ≤ 2(7+4x_i)/((49+50x_i)μ)`. -/
theorem qbound (hx : ∀ k, 0 ≤ x k) (i : Fin 7) (hxi : 0 < x i) :
    (∫ t in Ioi (0:ℝ), (1 + x i * t)⁻¹ * (1 + (7 + 2 * x i) / 9 * t) ^ (-(9:ℝ)/2))
      ≤ 2 * (7 + 4 * x i) / ((49 + 50 * x i) * ((7 + 2 * x i) / 9)) := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  set lam : ℝ := 11 * (7 + 2 * x i) / (49 + 50 * x i) with hlamdef
  set d1 : ℝ := x i * (2 * lam - lam ^ 2) with hd1def
  set d2 : ℝ := x i * lam ^ 2 * (x i - μ) with hd2def
  have h50 : (0:ℝ) < 49 + 50 * x i := by have := hx i; positivity
  -- pointwise bound
  have hpt : ∀ t ∈ Ioi (0:ℝ),
      (1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2)
        ≤ (1 + μ * t) ^ (-(9:ℝ)/2) - d1 * (t * (1 + μ * t) ^ (-(11:ℝ)/2))
          + d2 * (t ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2)) := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have hpe : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0.le]
    have hMpos : (0:ℝ) < 1 + μ * t := by nlinarith [mul_pos hμpos ht0]
    have hA13 : (0:ℝ) ≤ (1 + μ * t) ^ (-(13:ℝ)/2) := Real.rpow_nonneg hMpos.le _
    have e9 : (1 + μ * t) ^ (-(9:ℝ)/2) = (1 + μ * t) ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2) := by
      rw [← Real.rpow_natCast (1 + μ * t) 2, ← Real.rpow_add hMpos]; norm_num
    have e11 : (1 + μ * t) ^ (-(11:ℝ)/2) = (1 + μ * t) * (1 + μ * t) ^ (-(13:ℝ)/2) := by
      rw [show -(11:ℝ)/2 = 1 + -(13:ℝ)/2 by ring, Real.rpow_add hMpos, Real.rpow_one]
    rw [e9, e11]
    rw [show (1 + x i * t)⁻¹ * ((1 + μ * t) ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2))
        = ((1 + x i * t)⁻¹ * (1 + μ * t) ^ 2) * (1 + μ * t) ^ (-(13:ℝ)/2) by ring,
      show (1 + μ * t) ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2)
          - d1 * (t * ((1 + μ * t) * (1 + μ * t) ^ (-(13:ℝ)/2)))
          + d2 * (t ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2))
        = ((1 + μ * t) ^ 2 - d1 * (t * (1 + μ * t)) + d2 * t ^ 2)
            * (1 + μ * t) ^ (-(13:ℝ)/2) by ring]
    refine mul_le_mul_of_nonneg_right ?_ hA13
    rw [inv_mul_eq_div, div_le_iff₀ hpe, hd1def, hd2def]
    nlinarith [mul_nonneg (mul_nonneg hxi.le ht0.le)
      (sq_nonneg ((1 - lam) * (1 + μ * t) - lam * (x i - μ) * t))]
  -- integrability of the RHS
  have hRHSint : IntegrableOn (fun t => (1 + μ * t) ^ (-(9:ℝ)/2)
      - d1 * (t * (1 + μ * t) ^ (-(11:ℝ)/2)) + d2 * (t ^ 2 * (1 + μ * t) ^ (-(13:ℝ)/2)))
      (Ioi 0) :=
    ((integrable_P hμpos).sub ((integrable_tA11 hμpos).const_mul d1)).add
      ((integrable_t2A13 hμpos).const_mul d2)
  -- integral comparison
  have hmono := setIntegral_mono_on (integrable_hP i hμpos (hx i)) hRHSint measurableSet_Ioi hpt
  -- evaluate the RHS integral
  have hsub : IntegrableOn (fun t => (1 + μ * t) ^ (-(9:ℝ)/2)
      - d1 * (t * (1 + μ * t) ^ (-(11:ℝ)/2))) (Ioi 0) :=
    (integrable_P hμpos).sub ((integrable_tA11 hμpos).const_mul d1)
  rw [integral_add hsub ((integrable_t2A13 hμpos).const_mul d2),
    integral_sub (integrable_P hμpos) ((integrable_tA11 hμpos).const_mul d1),
    integral_const_mul, integral_const_mul, tInt9 hμpos, intTA11 hμpos, intT2A13 hμpos] at hmono
  refine hmono.trans (le_of_eq ?_)
  -- the optimal–weight algebraic identity
  rw [hd1def, hd2def, hlamdef, hμdef]
  have h7 : (0:ℝ) < 7 + 2 * x i := by have := hx i; linarith
  field_simp
  ring

end HarmonicMap
