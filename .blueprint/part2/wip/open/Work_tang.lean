module

public import P2.Work_amgm
public import P2.Work_br

/-!
# II.C.1: positivity and the tangent–line bound

`main.tex` lines 3317–3324 (D7a).  From the AM–GM bound `Z_i(t) ≥ (1+μ_i t)^{-9/2}` and the Laplace
representation `Γ_i = (35/32)∫ t^{-1/2} Z_i`, the comparison `∫ t^{-1/2}(1+μ_i t)^{-9/2} = (32/35)
μ_i^{-1/2}` gives `Γ_i ≥ μ_i^{-1/2}`, i.e. `1 ≤ μ_i Γ_i²`; in particular `Γ_i > 0`.
-/

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- `J(t) > 0` for `t ≥ 0`. -/
theorem jKer_pos (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) : 0 < jKer x t := by
  rw [jKer]; exact inv_pos.mpr (Real.sqrt_pos.mpr (prodKernel_pos hx ht))

/-- The pointwise AM–GM lower bound `(1+μ_i t)^{-9/2} ≤ Z_i(t) = J(t)/(1+x_i t)`. -/
theorem zKer_lower (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t) (i : Fin 7) :
    (1 + (7 + 2 * x i) / 9 * t) ^ (-(9:ℝ)/2) ≤ jKer x t / (1 + x i * t) := by
  have hμpos : (0:ℝ) < (7 + 2 * x i) / 9 := by have := hx i; positivity
  have hMpos : (0:ℝ) < 1 + (7 + 2 * x i) / 9 * t := by nlinarith [mul_nonneg hμpos.le ht]
  have hdi : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht]
  have hprodpos : 0 < prodKernel x t := prodKernel_pos hx ht
  have hZpos : 0 < jKer x t / (1 + x i * t) := div_pos (jKer_pos hx ht) hdi
  have hlowernn : 0 ≤ (1 + (7 + 2 * x i) / 9 * t) ^ (-(9:ℝ)/2) := Real.rpow_nonneg hMpos.le _
  have hamgm := prodKernel_amgm hx hsum ht i
  have hjsq : jKer x t ^ 2 = (prodKernel x t)⁻¹ := by
    rw [jKer, inv_pow, Real.sq_sqrt hprodpos.le]
  have hZsq : (jKer x t / (1 + x i * t)) ^ 2 = (prodKernel x t * (1 + x i * t) ^ 2)⁻¹ := by
    rw [div_pow, hjsq, div_eq_mul_inv, ← mul_inv]
  have hM9pos : (0:ℝ) < (1 + (7 + 2 * x i) / 9 * t) ^ 9 := by positivity
  have hlowsq : ((1 + (7 + 2 * x i) / 9 * t) ^ (-(9:ℝ)/2)) ^ 2
      = ((1 + (7 + 2 * x i) / 9 * t) ^ 9)⁻¹ := by
    rw [← Real.rpow_natCast ((1 + (7 + 2 * x i) / 9 * t) ^ (-(9:ℝ)/2)) 2,
      ← Real.rpow_mul hMpos.le, show (-(9:ℝ)/2 * (2:ℕ)) = -(9:ℝ) by norm_num,
      show (-(9:ℝ)) = -((9:ℕ):ℝ) by norm_num, Real.rpow_neg hMpos.le, Real.rpow_natCast]
  have hbasepos : (0:ℝ) < prodKernel x t * (1 + x i * t) ^ 2 := by positivity
  have hsqle : ((1 + (7 + 2 * x i) / 9 * t) ^ (-(9:ℝ)/2)) ^ 2
      ≤ (jKer x t / (1 + x i * t)) ^ 2 := by
    rw [hlowsq, hZsq, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le hbasepos hamgm
  exact le_of_pow_le_pow_left₀ (by norm_num) hZpos.le hsqle

/-- `t^{-1/2}(1+μt)^{-9/2}` is integrable on `(0,∞)` for `μ > 0`. -/
private theorem integrable_sqrtinv_lower {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun t => t ^ (-(1:ℝ)/2) * (1 + μ * t) ^ (-(9:ℝ)/2)) (Ioi 0) := by
  refine (integrable_sqrtinv_decay32 hμ).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mul ?_ ?_) measurableSet_Ioi
    · exact ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (ne_of_gt ht))
    · refine ContinuousOn.rpow_const
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn) ?_
      intro t ht; exact Or.inl (by nlinarith [mul_pos hμ (show (0:ℝ) < t from ht)] : _ ≠ _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0:ℝ) < t := ht
    have hMt : (1:ℝ) ≤ 1 + μ * t := by nlinarith [mul_pos hμ ht0]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht0.le _)
    exact Real.rpow_le_rpow_of_exponent_le hMt (by norm_num)

/-- **Tangent–line bound (a)** (`main.tex` lines 3317–3324): `1 ≤ μ_i Γ_i²`, `μ_i = (7+2x_i)/9`. -/
theorem lengthGamma_tangent (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35)
    (i : Fin 7) : 1 ≤ (7 + 2 * x i) / 9 * lengthGamma x i ^ 2 := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  have hcmp : (∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (1 + μ * t) ^ (-(9:ℝ)/2))
      ≤ ∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (jKer x t / (1 + x i * t)) := by
    refine setIntegral_mono_on (integrable_sqrtinv_lower hμpos)
      (integrable_jKerSqrtDiv1 hx hsum hd i) measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0:ℝ) < t := ht
    exact mul_le_mul_of_nonneg_left (zKer_lower hx hsum ht0.le i) (Real.rpow_nonneg ht0.le _)
  rw [tIntHalf9 hμpos] at hcmp
  have hbg := bridgeGamma hx hsum hd i
  have hGge : μ ^ (-(1:ℝ)/2) ≤ lengthGamma x i := by rw [hbg, hμdef]; rw [hμdef] at hcmp; linarith
  have hmnn : 0 ≤ μ ^ (-(1:ℝ)/2) := Real.rpow_nonneg hμpos.le _
  have hsq : (μ ^ (-(1:ℝ)/2)) ^ 2 ≤ lengthGamma x i ^ 2 := pow_le_pow_left₀ hmnn hGge 2
  have hm2 : μ * (μ ^ (-(1:ℝ)/2)) ^ 2 = 1 := by
    rw [← Real.rpow_natCast (μ ^ (-(1:ℝ)/2)) 2, ← Real.rpow_mul hμpos.le,
      show (-(1:ℝ)/2 * ((2:ℕ):ℝ)) = -(1:ℝ) by norm_num, Real.rpow_neg hμpos.le, Real.rpow_one]
    exact mul_inv_cancel₀ hμpos.ne'
  have := mul_le_mul_of_nonneg_left hsq hμpos.le
  rw [hm2] at this
  exact this

/-- (E.IM, positivity) `Γ_i > 0` from the tangent–line bound. -/
theorem lengthGamma_pos_lap (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35)
    (i : Fin 7) : 0 < lengthGamma x i := by
  have htan := lengthGamma_tangent hx hsum hd i
  have hμpos : (0:ℝ) < (7 + 2 * x i) / 9 := by have := hx i; positivity
  have hGnn : 0 ≤ lengthGamma x i := by
    rw [bridgeGamma hx hsum hd i]
    refine mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi (fun t ht => ?_))
    have ht0 : (0:ℝ) < t := ht
    exact mul_nonneg (Real.rpow_nonneg ht0.le _)
      (div_nonneg (jKer_nonneg x t) (by nlinarith [mul_nonneg (hx i) ht0.le]))
  rcases hGnn.lt_or_eq with h | h
  · exact h
  · rw [← h] at htan; norm_num at htan

end HarmonicMap

