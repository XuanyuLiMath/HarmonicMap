module

public import P2.Work_L0b

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- `0 < I(t)` for `t ≥ 0`: the integrand `(1 + t·s)^{-7/2} ≥ (1 + 7t)^{-7/2} > 0`. -/
theorem iKer_pos (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t) :
    0 < iKer x t := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have h7t : (0:ℝ) < 1 + 7 * t := by linarith
  have hc : (0:ℝ) < (1 + 7 * t) ^ (-(7:ℝ)/2) := Real.rpow_pos_of_pos h7t _
  have hIntA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2)) σ := by
    have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
      (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
    refine integrable_sphere_of_continuous 6 _ (Continuous.rpow_const
      (continuous_const.add (continuous_const.mul hscont)) ?_)
    intro ξ; left
    have hs := (powerForm_sphere_bound hx hsum ξ).1
    exact (by nlinarith [mul_nonneg ht hs] : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6)).ne'
  have hle : ∀ ξ : sphere (0 : 𝔼 6) 1, (1 + 7 * t) ^ (-(7:ℝ)/2)
      ≤ (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2) := by
    intro ξ
    have hs := powerForm_sphere_bound hx hsum ξ
    have hp1 : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by nlinarith [mul_nonneg ht hs.1]
    have hp2 : 1 + t * powerForm x 1 (ξ : 𝔼 6) ≤ 1 + 7 * t := by nlinarith [hs.2, ht]
    rw [show (-(7:ℝ)/2) = -((7:ℝ)/2) by ring, Real.rpow_neg hp1.le, Real.rpow_neg h7t.le]
    gcongr
  calc (0:ℝ) < (1 + 7 * t) ^ (-(7:ℝ)/2) := hc
    _ = ∫ _ : sphere (0 : 𝔼 6) 1, (1 + 7 * t) ^ (-(7:ℝ)/2) ∂σ := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ iKer x t := integral_mono (integrable_const _) hIntA hle

/-- **The Laplace ODE** (`main.tex` line 3516): `I'(t) = -(1/2) I(t) ∑ x_i/(1 + x_i t)`. -/
theorem hasDerivAt_iKer_ode (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (iKer x) (-(1/2) * iKer x t * ∑ i, x i / (1 + x i * t)) t := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hd := hasDerivAt_iKer' hx hsum ht
  convert hd using 1
  -- ∫ s (1+ts)^{-9/2} = ∑ x_i ∫ ξ_i² (1+ts)^{-9/2}
  have hlin : (∫ ξ, powerForm x 1 (ξ : 𝔼 6)
        * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ)
      = ∑ i, x i * ∫ ξ, (ξ : 𝔼 6) i ^ 2
        * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ := by
    have hint : ∀ i : Fin 7, Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        x i * ((ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2))) σ :=
      fun i => (integrable_sphere_of_continuous 6 _ (cont_coordSq_rpow hx hsum ht.le i _)).const_mul _
    rw [show (∑ i, x i * ∫ ξ, (ξ : 𝔼 6) i ^ 2
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ)
        = ∑ i, ∫ ξ, x i * ((ξ : 𝔼 6) i ^ 2
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) ∂σ
      from Finset.sum_congr rfl (fun i _ => (integral_const_mul (x i) _).symm)]
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    apply integral_congr_ae; filter_upwards with ξ
    rw [powerForm]
    simp only [pow_one, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  -- each ∫ ξ_i² (1+ts)^{-9/2} = iKer / (7 (1+x_i t))
  have heach : ∀ i : Fin 7, (∫ ξ, (ξ : 𝔼 6) i ^ 2
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ) = iKer x t / (7 * (1 + x i * t)) := by
    intro i
    have hd : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
    have hne : (7 : ℝ) * (1 + x i * t) ≠ 0 := by positivity
    rw [eq_div_iff hne]
    linear_combination -(iKer_ibp hx hsum ht i)
  have hfin : (∑ i, x i * (iKer x t / (7 * (1 + x i * t))))
      = iKer x t / 7 * ∑ i, x i / (1 + x i * t) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    have hd : (1:ℝ) + x i * t ≠ 0 := by
      have : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
      exact this.ne'
    field_simp
  rw [hlin,
    show (∑ i, x i * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ)
        = ∑ i, x i * (iKer x t / (7 * (1 + x i * t)))
      from Finset.sum_congr rfl (fun i _ => by rw [heach i]), hfin]
  ring

end HarmonicMap
