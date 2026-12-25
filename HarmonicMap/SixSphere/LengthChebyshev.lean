module

public import HarmonicMap.SixSphere.PowerDecay
public import HarmonicMap.SixSphere.LengthIntegrability
public import HarmonicMap.SixSphere.LengthBridge
public import HarmonicMap.Analysis.IntegralCauchySchwarz
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The diagonal and Cauchy comparisons of the inverse moments

`main.tex` lines 3317–3324 and 3510–3516.  The AM–GM tangent bound gives `1 ≤ μ_i Γ_i²`,
`μ_i = (7+2x_i)/9`, hence `Γ_i > 0`.  With `P(t) = (1+μ_i t)^{-9/2}`, the ratio `Z_i/P` is
nondecreasing and `1/(1+x_i t)` nonincreasing, so the single-crossing form of Chebyshev's inequality
gives `ν_ii·μ_i ≤ b(x_i)·χ_i`; and Cauchy–Schwarz with weight `J(t) dt` gives `ν_ij² ≤ ν_ii ν_jj`.
-/

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- `R(t) = (1+μt)^9/(∏(1+x_k t)·(1+x_i t)²)` is nondecreasing on `[0,∞)`. -/
theorem Rratio_mono (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (i : Fin 7) :
    MonotoneOn (fun t => (1 + (7 + 2 * x i) / 9 * t) ^ 9
      / (prodKernel x t * (1 + x i * t) ^ 2)) (Ici 0) := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  have hcontD : Continuous (fun t => prodKernel x t * (1 + x i * t) ^ 2) :=
    (continuous_prodKernel x).mul
      ((continuous_const.add (continuous_const.mul continuous_id)).pow 2)
  apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
  · -- continuity
    refine ContinuousOn.div ?_ hcontD.continuousOn ?_
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).pow 9).continuousOn
    · intro t ht
      have ht0 : (0:ℝ) ≤ t := ht
      exact (mul_pos (prodKernel_pos hx ht0) (by nlinarith [mul_nonneg (hx i) ht0] : _)).ne'
  · -- differentiability on Ioi 0
    rw [interior_Ici]
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    have hDne : prodKernel x s * (1 + x i * s) ^ 2 ≠ 0 :=
      (mul_pos (prodKernel_pos hx hs0.le) (by nlinarith [mul_nonneg (hx i) hs0.le] : _)).ne'
    exact (((((hasDerivAt_id s).const_mul μ).const_add 1).pow 9).div
      ((hasDerivAt_prodKernel x s).mul
        ((((hasDerivAt_id s).const_mul (x i)).const_add 1).pow 2)) hDne).differentiableAt
        |>.differentiableWithinAt
  · -- deriv ≥ 0 on Ioi 0
    rw [interior_Ici]
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    have hpe : (0:ℝ) < 1 + x i * s := by nlinarith [mul_nonneg (hx i) hs0.le]
    have hme : (0:ℝ) < 1 + μ * s := by nlinarith [mul_nonneg hμpos.le hs0.le]
    have hprod := prodKernel_pos hx hs0.le
    have hDne : prodKernel x s * (1 + x i * s) ^ 2 ≠ 0 := (mul_pos hprod (by positivity)).ne'
    set p : ℝ := ∏ j ∈ Finset.univ.erase i, (1 + x j * s) with hpdef
    set q : ℝ := ∑ k, (∏ j ∈ Finset.univ.erase k, (1 + x j * s)) * x k with hqdef
    have hpk : prodKernel x s = (1 + x i * s) * p := by
      rw [prodKernel, hpdef]
      exact (Finset.mul_prod_erase Finset.univ (fun j => 1 + x j * s) (Finset.mem_univ i)).symm
    have h1N : HasDerivAt (fun t : ℝ => 1 + μ * t) μ s := by
      simpa using ((hasDerivAt_id s).const_mul μ).const_add 1
    have h2D : HasDerivAt (fun t : ℝ => 1 + x i * t) (x i) s := by
      simpa using ((hasDerivAt_id s).const_mul (x i)).const_add 1
    have hN : HasDerivAt (fun t => (1 + μ * t) ^ 9) (9 * (1 + μ * s) ^ 8 * μ) s := by
      convert h1N.pow 9 using 1
    have hp2 : HasDerivAt (fun t : ℝ => (1 + x i * t) ^ 2) (2 * (1 + x i * s) * x i) s := by
      convert h2D.pow 2 using 1; push_cast; ring
    have hD : HasDerivAt (fun t => prodKernel x t * (1 + x i * t) ^ 2)
        (q * (1 + x i * s) ^ 2 + prodKernel x s * (2 * (1 + x i * s) * x i)) s := by
      convert (hasDerivAt_prodKernel x s).mul hp2 using 1
    have hR := hN.div hD hDne
    change 0 ≤ deriv ((fun t => (1 + μ * t) ^ 9)
      / (fun t => prodKernel x t * (1 + x i * t) ^ 2)) s
    rw [hR.deriv]
    apply div_nonneg _ (sq_nonneg _)
    -- Jensen, cleared of denominators
    have hJ : (q + 2 * x i * p) * (1 + μ * s) ≤ 9 * μ * prodKernel x s := by
      have hlog := logDeriv_le hx hsum hs0.le i
      rw [← hμdef] at hlog
      have hS1 : prodKernel x s * ((∑ k, x k / (1 + x k * s)) + 2 * (x i / (1 + x i * s)))
          = q + 2 * x i * p := by
        rw [mul_add, hqdef, ← prodKernel_logDeriv hx hs0]
        congr 1
        rw [hpk]; field_simp
      have h2 : q + 2 * x i * p ≤ prodKernel x s * (9 * μ / (1 + μ * s)) := by
        rw [← hS1]; exact mul_le_mul_of_nonneg_left hlog hprod.le
      have hfinal : prodKernel x s * (9 * μ / (1 + μ * s)) * (1 + μ * s)
          = 9 * μ * prodKernel x s := by
        field_simp
      have h3 := mul_le_mul_of_nonneg_right h2 hme.le
      rw [hfinal] at h3
      exact h3
    -- numerator identity and nonnegativity
    have hid : 9 * (1 + μ * s) ^ 8 * μ * (prodKernel x s * (1 + x i * s) ^ 2)
          - (1 + μ * s) ^ 9 * (q * (1 + x i * s) ^ 2 + prodKernel x s * (2 * (1 + x i * s) * x i))
        = (1 + μ * s) ^ 8 * (1 + x i * s) ^ 2
          * (9 * μ * prodKernel x s - (1 + μ * s) * (q + 2 * x i * p)) := by
      rw [hpk]; ring
    rw [hid]
    apply mul_nonneg (by positivity)
    nlinarith [hJ]

/-- `ρ = Z_i/P` is nondecreasing on `[0,∞)`. -/
theorem rho_mono (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (i : Fin 7) :
    MonotoneOn (fun t => (jKer x t / (1 + x i * t)) * (1 + (7 + 2 * x i) / 9 * t) ^ ((9:ℝ)/2))
      (Ici 0) := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  have hsqrt : ∀ t ∈ Ici (0:ℝ),
      √((1 + μ * t) ^ 9 / (prodKernel x t * (1 + x i * t) ^ 2))
        = (jKer x t / (1 + x i * t)) * (1 + μ * t) ^ ((9:ℝ)/2) := by
    intro t ht
    have ht0 : (0:ℝ) ≤ t := ht
    have hpe : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0]
    have hme : (0:ℝ) < 1 + μ * t := by nlinarith [mul_nonneg hμpos.le ht0]
    have hprod := prodKernel_pos hx ht0
    have hjsq : jKer x t ^ 2 = (prodKernel x t)⁻¹ := by
      rw [jKer, inv_pow, Real.sq_sqrt hprod.le]
    have hρnn : 0 ≤ (jKer x t / (1 + x i * t)) * (1 + μ * t) ^ ((9:ℝ)/2) :=
      mul_nonneg (div_nonneg (jKer_nonneg x t) hpe.le) (Real.rpow_nonneg hme.le _)
    have h92 : ((1 + μ * t) ^ ((9:ℝ)/2)) ^ 2 = (1 + μ * t) ^ 9 := by
      rw [← Real.rpow_natCast ((1 + μ * t) ^ ((9:ℝ)/2)) 2, ← Real.rpow_mul hme.le,
        show ((9:ℝ)/2 * ((2:ℕ):ℝ)) = ((9:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [← Real.sqrt_sq hρnn]
    congr 1
    rw [mul_pow, div_pow, hjsq, h92]
    field_simp
  refine MonotoneOn.congr (Real.sqrt_monotone.comp_monotoneOn (Rratio_mono hx hsum i)) ?_
  intro t ht
  rw [Function.comp_apply, hsqrt t ht]

/-- **Chebyshev correlation** for `x_i > 0`:
`(∫ J/(1+x_i t)²)(∫ P) ≤ (∫ J/(1+x_i t))(∫ (1+x_i t)⁻¹ P)` with `P = (1+μ_i t)^{-9/2}`. -/
theorem chebyshev_corr (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35)
    (i : Fin 7) (hxi : 0 < x i) :
    (∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2)
        * (∫ t in Ioi (0:ℝ), (1 + (7 + 2 * x i) / 9 * t) ^ (-(9:ℝ)/2))
      ≤ (∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t))
        * ∫ t in Ioi (0:ℝ), (1 + x i * t)⁻¹ * (1 + (7 + 2 * x i) / 9 * t) ^ (-(9:ℝ)/2) := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  set I1 := ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) with hI1
  set I2 := ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2 with hI2
  set I3 := ∫ t in Ioi (0:ℝ), (1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2) with hI3
  set I4 := ∫ t in Ioi (0:ℝ), (1 + μ * t) ^ (-(9:ℝ)/2) with hI4
  -- integrabilities
  have hf1 := integrable_jKerDiag hx hsum hd i
  have hf2 := integrable_jKerDiv1 hx hsum hd i
  have hf3 := integrable_hP i hμpos (hx i)
  have hf4 := integrable_P hμpos
  -- positivity of I4, I3, and I3 ≤ I4
  have hI4pos : 0 < I4 := by
    rw [hI4, setIntegral_pos_iff_support_of_nonneg_ae]
    · rw [show (Function.support fun t => (1 + μ * t) ^ (-(9:ℝ)/2)) ∩ Ioi 0 = Ioi 0 from ?_]
      · rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
      · ext t; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        refine ⟨fun h => h.2, fun ht => ⟨?_, ht⟩⟩
        exact (Real.rpow_pos_of_pos (by nlinarith [mul_pos hμpos ht]) _).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Real.rpow_nonneg (by nlinarith [mul_pos hμpos (show (0:ℝ) < t from ht)]) _
    · exact hf4
  have hI3pos : 0 < I3 := by
    rw [hI3, setIntegral_pos_iff_support_of_nonneg_ae]
    · rw [show (Function.support fun t => (1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2)) ∩ Ioi 0
          = Ioi 0 from ?_]
      · rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
      · ext t; simp only [mem_inter_iff, Function.mem_support, mem_Ioi]
        refine ⟨fun h => h.2, fun ht => ⟨?_, ht⟩⟩
        have ht0 : (0:ℝ) < t := ht
        exact (mul_pos (by positivity)
          (Real.rpow_pos_of_pos (by nlinarith [mul_pos hμpos ht0]) _)).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0:ℝ) < t := ht
      exact mul_nonneg (by positivity)
        (Real.rpow_nonneg (by nlinarith [mul_pos hμpos ht0]) _)
    · exact hf3
  have hI34 : I3 ≤ I4 := by
    rw [hI3, hI4]
    refine setIntegral_mono_on hf3 hf4 measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0:ℝ) < t := ht
    have hPnn : (0:ℝ) ≤ (1 + μ * t) ^ (-(9:ℝ)/2) :=
      Real.rpow_nonneg (by nlinarith [mul_pos hμpos ht0]) _
    have hxe : (1:ℝ) ≤ 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0.le]
    calc (1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2)
        ≤ 1 * (1 + μ * t) ^ (-(9:ℝ)/2) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hxe) hPnn
      _ = (1 + μ * t) ^ (-(9:ℝ)/2) := one_mul _
  -- the crossing point
  set c : ℝ := I3 / I4 with hc
  have hcpos : 0 < c := div_pos hI3pos hI4pos
  have hcle : c ≤ 1 := by rw [hc, div_le_one hI4pos]; exact hI34
  set t₀ : ℝ := (1 - c) / (c * x i) with ht₀def
  have ht₀nn : 0 ≤ t₀ := by
    rw [ht₀def]; apply div_nonneg (by linarith) (by positivity)
  have hht₀ : (1 + x i * t₀)⁻¹ = c := by
    rw [ht₀def]; field_simp; ring
  -- monotonicity data
  have hρmono := rho_mono hx hsum i
  set ρ : ℝ → ℝ := fun t => (jKer x t / (1 + x i * t)) * (1 + μ * t) ^ ((9:ℝ)/2) with hρdef
  set ρ₀ : ℝ := ρ t₀ with hρ₀
  -- the four–term integrand `G`
  set G : ℝ → ℝ := fun t => jKer x t / (1 + x i * t) ^ 2 - c * (jKer x t / (1 + x i * t))
    - ρ₀ * ((1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2))
    + ρ₀ * c * (1 + μ * t) ^ (-(9:ℝ)/2) with hGdef
  have hPμ : ∀ t, 0 ≤ t → (1 + μ * t) ^ ((9:ℝ)/2) * (1 + μ * t) ^ (-(9:ℝ)/2) = 1 := by
    intro t ht
    have : (0:ℝ) < 1 + μ * t := by nlinarith [mul_nonneg hμpos.le ht]
    rw [← Real.rpow_add this]; norm_num
  -- `G t = (ρ t - ρ₀)(h t - c) P t`
  have hGeq : ∀ t, 0 ≤ t → G t
      = (ρ t - ρ₀) * ((1 + x i * t)⁻¹ - c) * (1 + μ * t) ^ (-(9:ℝ)/2) := by
    intro t ht
    have hpe : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht]
    have hPpos : (0:ℝ) < (1 + μ * t) ^ (-(9:ℝ)/2) :=
      Real.rpow_pos_of_pos (by nlinarith [mul_nonneg hμpos.le ht]) _
    have hQ : (1 + μ * t) ^ ((9:ℝ)/2) = ((1 + μ * t) ^ (-(9:ℝ)/2))⁻¹ := by
      rw [← one_div, eq_div_iff hPpos.ne']; exact hPμ t ht
    rw [hGdef, hρdef]
    simp only [hQ]
    field_simp
    ring
  -- `G t ≤ 0`
  have hGle : ∀ t ∈ Ioi (0:ℝ), G t ≤ 0 := by
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have hpe : (0:ℝ) < 1 + x i * t := by nlinarith [mul_nonneg (hx i) ht0.le]
    have hPnn : (0:ℝ) ≤ (1 + μ * t) ^ (-(9:ℝ)/2) :=
      Real.rpow_nonneg (by nlinarith [mul_pos hμpos ht0]) _
    rw [hGeq t ht0.le]
    have hsign : (ρ t - ρ₀) * ((1 + x i * t)⁻¹ - c) ≤ 0 := by
      rw [← hht₀]
      rcases le_total t t₀ with hle | hle
      · have h1 : ρ t ≤ ρ₀ := hρmono ht0.le ht₀nn hle
        have h2 : (1 + x i * t₀)⁻¹ ≤ (1 + x i * t)⁻¹ := by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by nlinarith [mul_nonneg (hx i) ht0.le])
            (by nlinarith [mul_le_mul_of_nonneg_left hle (hx i)])
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · have h1 : ρ₀ ≤ ρ t := hρmono ht₀nn ht0.le hle
        have h2 : (1 + x i * t)⁻¹ ≤ (1 + x i * t₀)⁻¹ := by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by nlinarith [mul_nonneg (hx i) ht₀nn])
            (by nlinarith [mul_le_mul_of_nonneg_left hle (hx i)])
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg hsign hPnn
  -- integrability of `G`
  have hintG : IntegrableOn G (Ioi 0) := by
    rw [hGdef]
    exact (((hf1.sub (hf2.const_mul c)).sub (hf3.const_mul ρ₀)).add (hf4.const_mul (ρ₀ * c)))
  -- `∫ G = I2 - c I1 - ρ₀ I3 + ρ₀ c I4`
  have hABC : IntegrableOn (fun t => jKer x t / (1 + x i * t) ^ 2 - c * (jKer x t / (1 + x i * t))
      - ρ₀ * ((1 + x i * t)⁻¹ * (1 + μ * t) ^ (-(9:ℝ)/2))) (Ioi 0) :=
    (hf1.sub (hf2.const_mul c)).sub (hf3.const_mul ρ₀)
  have hAB : IntegrableOn (fun t => jKer x t / (1 + x i * t) ^ 2
      - c * (jKer x t / (1 + x i * t))) (Ioi 0) := hf1.sub (hf2.const_mul c)
  have hGint : (∫ t in Ioi (0:ℝ), G t) = I2 - c * I1 - ρ₀ * I3 + ρ₀ * c * I4 := by
    simp only [hGdef]
    rw [integral_add hABC (hf4.const_mul (ρ₀ * c)), integral_sub hAB (hf3.const_mul ρ₀),
      integral_sub hf1 (hf2.const_mul c), integral_const_mul, integral_const_mul,
      integral_const_mul]
  -- conclude
  have hle0 : (∫ t in Ioi (0:ℝ), G t) ≤ 0 :=
    setIntegral_nonpos measurableSet_Ioi hGle
  rw [hGint] at hle0
  -- with `c = I3/I4`, the `ρ₀` terms cancel: `I2 - c I1 ≤ 0`
  have hcancel : ρ₀ * c * I4 = ρ₀ * I3 := by
    rw [hc]; field_simp
  rw [hcancel] at hle0
  -- `I2 ≤ c I1 = (I3/I4) I1`, so `I2 I4 ≤ I1 I3`
  have : I2 ≤ c * I1 := by linarith
  rw [hc, div_mul_eq_mul_div, le_div_iff₀ hI4pos] at this
  nlinarith [this]

/-- Cauchy–Schwarz on the Laplace side: `((9/2)∫ J/((1+x_i t)(1+x_j t)))² ≤ N_i N_j`. -/
theorem lengthNu_sq_le (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35)
    (i j : Fin 7) :
    ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / ((1 + x i * t) * (1 + x j * t))) ^ 2
      ≤ ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2)
        * ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x j * t) ^ 2) := by
  have hcs := sq_integral_le_of_sq_le (μ := volume.restrict (Ioi (0:ℝ)))
    (h := fun t => jKer x t / ((1 + x i * t) * (1 + x j * t)))
    (f := fun t => jKer x t / (1 + x i * t) ^ 2) (g := fun t => jKer x t / (1 + x j * t) ^ 2)
    (integrable_jKerDiv2 hx hsum hd i j) (integrable_jKerDiag hx hsum hd i)
    (integrable_jKerDiag hx hsum hd j)
    (fun t => div_nonneg (jKer_nonneg x t) (sq_nonneg _))
    (fun t => div_nonneg (jKer_nonneg x t) (sq_nonneg _))
    (fun t => le_of_eq (by rw [div_pow, mul_pow, div_mul_div_comm, ← pow_two]))
  calc ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / ((1 + x i * t) * (1 + x j * t))) ^ 2
      = (9/2) ^ 2 * (∫ t in Ioi (0:ℝ), jKer x t / ((1 + x i * t) * (1 + x j * t))) ^ 2 := by ring
    _ ≤ (9/2) ^ 2 * ((∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2)
          * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x j * t) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2)
          * ((9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x j * t) ^ 2) := by ring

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

/-- **Tangent–line bound** (`main.tex` lines 3317–3324): `1 ≤ μ_i Γ_i²`, `μ_i = (7+2x_i)/9`. -/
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
