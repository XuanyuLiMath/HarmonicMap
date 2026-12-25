module

public import P2.Work_L0c

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- `P(t) = ∏_k (1 + x_k t)`. -/
noncomputable def prodKernel (x : Fin 7 → ℝ) (t : ℝ) : ℝ := ∏ k, (1 + x k * t)

/-- `J(t) = (∏_k (1 + x_k t))^{-1/2}`. -/
noncomputable def jKer (x : Fin 7 → ℝ) (t : ℝ) : ℝ := (Real.sqrt (prodKernel x t))⁻¹

theorem prodKernel_pos (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) : 0 < prodKernel x t := by
  rw [prodKernel]
  apply Finset.prod_pos
  intro i _
  nlinarith [mul_nonneg (hx i) ht]

theorem hasDerivAt_prodKernel (x : Fin 7 → ℝ) (t : ℝ) :
    HasDerivAt (prodKernel x)
      (∑ i, (∏ j ∈ Finset.univ.erase i, (1 + x j * t)) * x i) t := by
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin 7)),
      HasDerivAt (fun t : ℝ => 1 + x i * t) (x i) t := by
    intro i _
    simpa using (HasDerivAt.const_mul (x i) (hasDerivAt_id t)).const_add 1
  have h := HasDerivAt.finsetProd hf
  refine h.congr_deriv ?_
  apply Finset.sum_congr rfl; intro i _; rw [smul_eq_mul]

theorem iKer_le_one (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t) :
    iKer x t ≤ 1 := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  have hIntA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2)) σ := by
    refine integrable_sphere_of_continuous 6 _ (Continuous.rpow_const
      (continuous_const.add (continuous_const.mul hscont)) ?_)
    intro ξ; left
    have hs := (powerForm_sphere_bound hx hsum ξ).1
    exact (by nlinarith [mul_nonneg ht hs] : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6)).ne'
  rw [iKer]
  calc ∫ ξ, (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2) ∂σ
      ≤ ∫ _ : sphere (0 : 𝔼 6) 1, (1:ℝ) ∂σ := by
        refine integral_mono hIntA (integrable_const _) (fun ξ => ?_)
        show (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2) ≤ 1
        have hs := (powerForm_sphere_bound hx hsum ξ).1
        have h1 : (1:ℝ) ≤ 1 + t * powerForm x 1 (ξ : 𝔼 6) := by nlinarith [mul_nonneg ht hs]
        exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

theorem iKer_ge_lb (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t) :
    (1 + 7 * t) ^ (-(7:ℝ)/2) ≤ iKer x t := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have h7t : (0:ℝ) < 1 + 7 * t := by linarith
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  have hIntA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2)) σ := by
    refine integrable_sphere_of_continuous 6 _ (Continuous.rpow_const
      (continuous_const.add (continuous_const.mul hscont)) ?_)
    intro ξ; left
    have hs := (powerForm_sphere_bound hx hsum ξ).1
    exact (by nlinarith [mul_nonneg ht hs] : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6)).ne'
  rw [iKer]
  calc (1 + 7 * t) ^ (-(7:ℝ)/2)
      = ∫ _ : sphere (0 : 𝔼 6) 1, (1 + 7 * t) ^ (-(7:ℝ)/2) ∂σ := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ ξ, (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2) ∂σ := by
        refine integral_mono (integrable_const _) hIntA (fun ξ => ?_)
        show (1 + 7 * t) ^ (-(7:ℝ)/2) ≤ (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2)
        have hs := powerForm_sphere_bound hx hsum ξ
        have hp1 : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by nlinarith [mul_nonneg ht hs.1]
        have hp2 : 1 + t * powerForm x 1 (ξ : 𝔼 6) ≤ 1 + 7 * t := by nlinarith [hs.2, ht]
        rw [show (-(7:ℝ)/2) = -((7:ℝ)/2) by ring, Real.rpow_neg hp1.le, Real.rpow_neg h7t.le]
        gcongr

/-- `I(t) → 1` as `t → 0⁺`, by the squeeze `(1 + 7t)^{-7/2} ≤ I(t) ≤ 1`. -/
theorem iKer_tendsto_one (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) :
    Tendsto (iKer x) (𝓝[>] 0) (𝓝 1) := by
  have hlow : Tendsto (fun t : ℝ => (1 + 7 * t) ^ (-(7:ℝ)/2)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ => (1 + 7 * t) ^ (-(7:ℝ)/2)) 0 :=
      ContinuousAt.rpow_const (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (Or.inl (by norm_num))
    have h : Tendsto (fun t : ℝ => (1 + 7 * t) ^ (-(7:ℝ)/2)) (𝓝[>] 0)
        (𝓝 ((1 + 7 * (0:ℝ)) ^ (-(7:ℝ)/2))) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    rw [show ((1 + 7 * (0:ℝ)) ^ (-(7:ℝ)/2)) = 1 by norm_num] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iKer_ge_lb hx hsum (le_of_lt ht)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact iKer_le_one hx hsum (le_of_lt ht)

end HarmonicMap
