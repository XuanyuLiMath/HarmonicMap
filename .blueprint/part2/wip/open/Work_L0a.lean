module

public import P2.PowerForm
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open MeasureTheory Real Filter Topology Set Metric

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- `s(ξ) = powerForm x 1 ξ` is nonneg and ≤ 7 on the sphere. -/
theorem powerForm_sphere_bound (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7)
    (ξ : sphere (0 : 𝔼 6) 1) : 0 ≤ powerForm x 1 (ξ : 𝔼 6) ∧ powerForm x 1 (ξ : 𝔼 6) ≤ 7 := by
  have hsq : ∑ k, (ξ : 𝔼 6) k ^ 2 = 1 := sum_sq_sphere ξ
  have hle : ∀ k, (ξ : 𝔼 6) k ^ 2 ≤ 1 := by
    intro k
    have := Finset.single_le_sum (f := fun j => (ξ : 𝔼 6) j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    rw [hsq] at this; exact this
  refine ⟨?_, ?_⟩
  · simp only [powerForm, pow_one]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _)
  · simp only [powerForm, pow_one]
    calc ∑ k, x k * (ξ : 𝔼 6) k ^ 2 ≤ ∑ k, x k * 1 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hle k) (hx k)
      _ = 7 := by simp [hsum]

/-- The Laplace kernel `I(t) = ∫_S (1 + t·s)^{-7/2}`. -/
noncomputable def iKer (x : Fin 7 → ℝ) (t : ℝ) : ℝ :=
  ∫ ξ, (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2) ∂(sphereMeasure (𝔼 6))

/-- Differentiation under the integral sign for `iKer` at `t₀ > 0`. -/
theorem hasDerivAt_iKer (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (iKer x)
      (∫ ξ, 1 * powerForm x 1 (ξ : 𝔼 6) * (-(7:ℝ)/2)
        * (1 + t₀ * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2 - 1)
        ∂(sphereMeasure (𝔼 6))) t₀ := by
  set σ := sphereMeasure (𝔼 6) with hσ
  set S : Set ℝ := Ioo (t₀/2) (2*t₀) with hSdef
  have hsnbhd : S ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  set F : ℝ → sphere (0 : 𝔼 6) 1 → ℝ :=
    fun t ξ => (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2) with hF
  set F' : ℝ → sphere (0 : 𝔼 6) 1 → ℝ :=
    fun t ξ => 1 * powerForm x 1 (ξ : 𝔼 6) * (-(7:ℝ)/2)
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2 - 1) with hF'
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  have hpos : ∀ (t : ℝ), 0 ≤ t → ∀ ξ : sphere (0 : 𝔼 6) 1,
      0 < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by
    intro t ht ξ
    have h1 := (powerForm_sphere_bound hx hsum ξ).1
    have : 0 ≤ t * powerForm x 1 (ξ : 𝔼 6) := mul_nonneg ht h1
    linarith
  have hFcont : ∀ t : ℝ, 0 ≤ t → Continuous (F t) := by
    intro t ht
    refine Continuous.rpow_const (by fun_prop) ?_
    intro ξ; left; exact (hpos t ht ξ).ne'
  have hdiff : ∀ᵐ ξ ∂σ, ∀ t ∈ S, HasDerivAt (fun t => F t ξ) (F' t ξ) t := by
    filter_upwards with ξ
    intro t htS
    have ht0 : 0 < t := by have := htS.1; linarith
    have hinner : HasDerivAt (fun t : ℝ => 1 + t * powerForm x 1 (ξ : 𝔼 6))
        (1 * powerForm x 1 (ξ : 𝔼 6)) t :=
      ((hasDerivAt_id t).mul_const _).const_add 1
    exact hinner.rpow_const (Or.inl (hpos t ht0.le ξ).ne')
  have hbound : ∀ᵐ ξ ∂σ, ∀ t ∈ S, ‖F' t ξ‖ ≤ (49:ℝ)/2 := by
    filter_upwards with ξ
    intro t htS
    have ht0 : 0 < t := by have := htS.1; linarith
    have hs := powerForm_sphere_bound hx hsum ξ
    have hp := hpos t ht0.le ξ
    have hrpnn : 0 ≤ (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2 - 1) := by positivity
    have hrp1 : (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2 - 1) ≤ 1 := by
      rw [show (-(7:ℝ)/2 - 1) = -((9:ℝ)/2) by ring, Real.rpow_neg hp.le,
        inv_le_one₀ (by positivity)]
      exact Real.one_le_rpow (by linarith [hs.1, mul_nonneg ht0.le hs.1]) (by norm_num)
    have hBnn : 0 ≤ (7:ℝ)/2 * (powerForm x 1 (ξ : 𝔼 6)
        * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2 - 1)) :=
      mul_nonneg (by norm_num) (mul_nonneg hs.1 hrpnn)
    simp only [hF', Real.norm_eq_abs]
    rw [show (1:ℝ) * powerForm x 1 (ξ : 𝔼 6) * (-(7:ℝ)/2)
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2 - 1)
        = -((7:ℝ)/2 * (powerForm x 1 (ξ : 𝔼 6)
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2 - 1))) by ring,
      abs_neg, abs_of_nonneg hBnn]
    calc (7:ℝ)/2 * (powerForm x 1 (ξ : 𝔼 6)
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2 - 1))
        ≤ (7:ℝ)/2 * (7 * 1) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul hs.2 hrp1 hrpnn (by norm_num)
      _ = (49:ℝ)/2 := by ring
  have hFmeas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) σ := by
    filter_upwards [hsnbhd] with t htS
    have ht0 : 0 < t := by have := htS.1; linarith
    exact (hFcont t ht0.le).aestronglyMeasurable
  have hFint : Integrable (F t₀) σ := integrable_sphere_of_continuous 6 _ (hFcont t₀ ht₀.le)
  have hF'meas : AEStronglyMeasurable (F' t₀) σ := by
    refine Continuous.aestronglyMeasurable ?_
    rw [hF']
    refine (Continuous.mul (by fun_prop) ?_)
    refine Continuous.rpow_const (by fun_prop) ?_
    intro ξ; left; exact (hpos t₀ ht₀.le ξ).ne'
  have hbint : Integrable (fun _ : sphere (0 : 𝔼 6) 1 => (49:ℝ)/2) σ := integrable_const _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ => (49:ℝ)/2)
    hsnbhd hFmeas hFint hF'meas hbound hbint hdiff
  exact key.2

end HarmonicMap
