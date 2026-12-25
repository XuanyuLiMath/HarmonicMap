module

public import P2.Work_decay
public import P2.Work_tint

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
      (continuousOn_jKer hx) ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn)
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

end HarmonicMap
