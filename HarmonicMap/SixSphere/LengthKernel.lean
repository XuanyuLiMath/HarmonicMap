module

public import HarmonicMap.Defs.LengthLaplace
public import HarmonicMap.Sphere.PowerForm
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The radial Laplace kernel of the first length

`main.tex` lines 3483–3516.  For `x_i ≥ 0` with `∑ x_i = 7`, the negative moments of
`φ = (∑ x_i ξ_i²)^{1/2}` on `S⁶` are expressed through the Laplace kernel
`I(t) = ∫_{S⁶} (1 + t φ²)^{-7/2}`.  Differentiating under the integral sign and the one-coordinate
integration by parts give the Laplace ODE `I'(t) = -(1/2) I(t) ∑ x_k/(1+x_k t)`, whose solution is
the product `J(t) = (∏_k (1 + x_k t))^{-1/2}`; and the coordinate moment
`7 ∫ ξ_i² (1+t φ²)^{-9/2} = J(t)/(1 + x_i t)`.
-/

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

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

/-- Continuity on the sphere of `ξ ↦ ξ_i^2 · (1 + t·s)^p` for `t ≥ 0`. -/
theorem cont_coordSq_rpow (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 ≤ t)
    (i : Fin 7) (p : ℝ) :
    Continuous (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ p) := by
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  have hcoord : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i) :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  refine (hcoord.pow 2).mul (Continuous.rpow_const (by fun_prop) ?_)
  intro ξ
  left
  have hs := (powerForm_sphere_bound hx hsum ξ).1
  have : (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by nlinarith [mul_nonneg ht hs]
  exact this.ne'

/-- The simplified derivative of `iKer`: `I'(t) = -(7/2) ∫ s (1 + t·s)^{-9/2}`. -/
theorem hasDerivAt_iKer' (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (iKer x)
      ((-(7:ℝ)/2) * ∫ ξ, powerForm x 1 (ξ : 𝔼 6)
        * (1 + t₀ * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂(sphereMeasure (𝔼 6))) t₀ := by
  have h := hasDerivAt_iKer hx hsum ht₀
  convert h using 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [show (-(7:ℝ)/2 - 1) = -(9:ℝ)/2 by ring]
  ring

/-- (`main.tex` lines 3493–3495): `I(t) = 7(1 + x_i t) ∫ ξ_i² (1 + t·s)^{-9/2}`. -/
theorem iKer_ibp (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t) (i : Fin 7) :
    iKer x t = 7 * (1 + x i * t) * ∫ ξ, (ξ : 𝔼 6) i ^ 2
      * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂(sphereMeasure (𝔼 6)) := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  set F : ℝ → ℝ := fun w => (1 + t * w) ^ (-(7:ℝ)/2) with hFdef
  set F' : ℝ → ℝ := fun w => t * 1 * (-(7:ℝ)/2) * (1 + t * w) ^ (-(7:ℝ)/2 - 1) with hF'def
  have hposw : ∀ ξ : sphere (0 : 𝔼 6) 1, 0 < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by
    intro ξ
    have hs := (powerForm_sphere_bound hx hsum ξ).1
    nlinarith [mul_nonneg ht.le hs]
  have hF : ∀ ξ ∈ sphere (0 : 𝔼 6) 1, ContDiffAt ℝ ∞ F (powerForm x 1 ξ) := by
    intro ξ hξ
    have hne : (1 + t * powerForm x 1 ξ) ≠ 0 := by
      have := hposw ⟨ξ, hξ⟩; exact this.ne'
    have hpoly : ContDiffAt ℝ ∞ (fun w : ℝ => 1 + t * w) (powerForm x 1 ξ) := by fun_prop
    exact hpoly.rpow_const_of_ne hne
  have hF' : ∀ ξ ∈ sphere (0 : 𝔼 6) 1,
      HasDerivAt F (F' (powerForm x 1 ξ)) (powerForm x 1 ξ) := by
    intro ξ hξ
    have hne : (1 + t * powerForm x 1 ξ) ≠ 0 := by
      have := hposw ⟨ξ, hξ⟩; exact this.ne'
    have hb : HasDerivAt (fun w : ℝ => 1 + t * w) (t * 1) (powerForm x 1 ξ) :=
      (HasDerivAt.const_mul t (hasDerivAt_id _)).const_add 1
    exact hb.rpow_const (Or.inl hne)
  obtain ⟨hint, hzero⟩ := zeroMean_coord_ibp x i hF hF'
  -- pointwise rewrite of the IBP integrand
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (1 - 7 * (ξ : 𝔼 6) i ^ 2) * F (powerForm x 1 ξ)
        + 2 * (ξ : 𝔼 6) i ^ 2 * (x i - powerForm x 1 ξ) * F' (powerForm x 1 ξ)
      = (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2)
        - 7 * (1 + x i * t) * ((ξ : 𝔼 6) i ^ 2
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) := by
    intro ξ
    have hp := hposw ξ
    set s := powerForm x 1 (ξ : 𝔼 6) with hs
    have hAB : (1 + t * s) ^ (-(7:ℝ)/2) = (1 + t * s) * (1 + t * s) ^ (-(9:ℝ)/2) := by
      rw [show (-(7:ℝ)/2) = 1 + (-(9:ℝ)/2) by ring, Real.rpow_add hp, Real.rpow_one]
    have hF'exp : (1 + t * s) ^ (-(7:ℝ)/2 - 1) = (1 + t * s) ^ (-(9:ℝ)/2) := by
      rw [show (-(7:ℝ)/2 - 1) = -(9:ℝ)/2 by ring]
    simp only [hFdef, hF'def, hF'exp]
    rw [hAB]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)] at hzero
  -- split the integral
  have hIntA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2)) σ := by
    refine integrable_sphere_of_continuous 6 _ (Continuous.rpow_const ?_ ?_)
    · exact continuous_const.add (continuous_const.mul hscont)
    · intro ξ; left; exact (hposw ξ).ne'
  have hIntB0 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) σ :=
    integrable_sphere_of_continuous 6 _ (cont_coordSq_rpow hx hsum ht.le i _)
  have hIntB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      7 * (1 + x i * t) * ((ξ : 𝔼 6) i ^ 2
        * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2))) σ := hIntB0.const_mul _
  rw [integral_sub hIntA hIntB, integral_const_mul] at hzero
  have hI : iKer x t = ∫ ξ, (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2) ∂σ := rfl
  rw [hI]; linarith [hzero]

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

/-- **The Laplace ODE** (`main.tex` lines 3493–3495): `I'(t) = -(1/2) I(t) ∑ x_i/(1 + x_i t)`. -/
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
      fun i =>
        (integrable_sphere_of_continuous 6 _ (cont_coordSq_rpow hx hsum ht.le i _)).const_mul _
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

/-- `P(t) > 0` for `t ≥ 0`. -/
theorem prodKernel_pos (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 ≤ t) : 0 < prodKernel x t := by
  rw [prodKernel]
  apply Finset.prod_pos
  intro i _
  nlinarith [mul_nonneg (hx i) ht]

/-- The derivative of the product `P(t) = ∏_k (1 + x_k t)`. -/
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

/-- `I(t) ≤ 1` for `t ≥ 0`. -/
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
        change (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2) ≤ 1
        have hs := (powerForm_sphere_bound hx hsum ξ).1
        have h1 : (1:ℝ) ≤ 1 + t * powerForm x 1 (ξ : 𝔼 6) := by nlinarith [mul_nonneg ht hs]
        exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

/-- `(1 + 7 t)^{-7/2} ≤ I(t)`, as `φ² ≤ 7` on the sphere. -/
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
        change (1 + 7 * t) ^ (-(7:ℝ)/2) ≤ (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(7:ℝ)/2)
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

/-- `P(t) ∑ x_i/(1+x_i t) = ∑_i (∏_{j≠i}(1+x_j t)) x_i`. -/
private theorem prodKernel_logderiv (hx : ∀ k, 0 ≤ x k) {t : ℝ} (ht : 0 < t) :
    prodKernel x t * (∑ i, x i / (1 + x i * t))
      = ∑ i, (∏ j ∈ Finset.univ.erase i, (1 + x j * t)) * x i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  have hd : (1:ℝ) + x i * t ≠ 0 := by
    have : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
    exact this.ne'
  have hfac : prodKernel x t = (1 + x i * t) * ∏ j ∈ Finset.univ.erase i, (1 + x j * t) :=
    (Finset.mul_prod_erase Finset.univ (fun j => 1 + x j * t) (Finset.mem_univ i)).symm
  rw [hfac]
  field_simp

/-- (`main.tex` lines 3493–3495): `I(t) = J(t) = (∏_k (1 + x_k t))^{-1/2}` for `t > 0`. -/
theorem iKer_eq_jKer (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t) :
    iKer x t = jKer x t := by
  set W : ℝ → ℝ := fun s => iKer x s ^ 2 * prodKernel x s with hW
  -- derivative of W is zero on (0,∞)
  have hWderiv : ∀ s : ℝ, 0 < s → HasDerivAt W 0 s := by
    intro s hs
    have h1 := hasDerivAt_iKer_ode hx hsum hs
    have hP := hasDerivAt_prodKernel x s
    have hd := (h1.pow 2).mul hP
    rw [hW]
    convert hd using 1
    rw [← prodKernel_logderiv hx hs]
    simp only [Pi.pow_apply]
    generalize (∑ i, x i / (1 + x i * s)) = S
    ring
  have hWcont : ∀ s : ℝ, 0 < s → ContinuousAt W s := fun s hs => (hWderiv s hs).continuousAt
  -- W constant on (0,∞)
  have hconst : ∀ a b : ℝ, 0 < a → a < b → W a = W b := by
    intro a b ha hab
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) hab
      (fun y hy => (hWcont y (lt_of_lt_of_le ha hy.1)).continuousWithinAt)
      (fun y hy => hWderiv y (lt_trans ha hy.1))
    have : W b - W a = 0 := by
      have hb : b - a ≠ 0 := by linarith
      field_simp at hc'
      linarith [hc']
    linarith
  -- W → 1 as s → 0⁺
  have hPtend : Tendsto (prodKernel x) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (prodKernel x) 0 := by
      have : Continuous (prodKernel x) := by
        change Continuous (fun s => ∏ k, (1 + x k * s)); fun_prop
      exact this.continuousAt
    have h0 : prodKernel x 0 = 1 := by simp [prodKernel]
    have hh : Tendsto (prodKernel x) (𝓝[>] 0) (𝓝 (prodKernel x 0)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at hh
  have hWlim : Tendsto W (𝓝[>] 0) (𝓝 1) := by
    have h := ((iKer_tendsto_one hx hsum).pow 2).mul hPtend
    simpa using h
  -- hence W t = 1
  have hWval : W t = 1 := by
    have heq : W =ᶠ[𝓝[>] 0] (fun _ => W t) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rcases lt_trichotomy s t with h | h | h
      · exact hconst s t hs h
      · rw [h]
      · exact (hconst t s ht h).symm
    have hlim1 : Tendsto W (𝓝[>] 0) (𝓝 (W t)) := Tendsto.congr' heq.symm tendsto_const_nhds
    exact tendsto_nhds_unique hlim1 hWlim
  -- conclude iKer = jKer
  have hP := prodKernel_pos hx ht.le
  have hjsq : jKer x t ^ 2 = (prodKernel x t)⁻¹ := by
    rw [jKer, inv_pow, Real.sq_sqrt hP.le]
  have hiKpos := iKer_pos hx hsum ht.le
  have hjpos : 0 < jKer x t := by
    rw [jKer]; exact inv_pos.mpr (Real.sqrt_pos.mpr hP)
  have hik2 : iKer x t ^ 2 = jKer x t ^ 2 := by
    rw [hjsq]
    have hWval' : iKer x t ^ 2 * prodKernel x t = 1 := hWval
    field_simp
    linarith [hWval']
  have hfac : (iKer x t - jKer x t) * (iKer x t + jKer x t) = 0 := by linear_combination hik2
  rcases mul_eq_zero.mp hfac with h | h
  · linarith [sub_eq_zero.mp h]
  · linarith

/-- (`main.tex` lines 3493–3495): `7 ∫ ξ_i² (1+t·s)^{-9/2} = J(t)/(1 + x_i t) = Z_i(t)`. -/
theorem iKer_moment2 (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t) (i : Fin 7) :
    7 * ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)
      ∂(sphereMeasure (𝔼 6)) = jKer x t / (1 + x i * t) := by
  have h := iKer_ibp hx hsum ht i
  rw [iKer_eq_jKer hx hsum ht] at h
  have hd : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht.le]
  rw [eq_div_iff hd.ne']
  linear_combination -h

end HarmonicMap
