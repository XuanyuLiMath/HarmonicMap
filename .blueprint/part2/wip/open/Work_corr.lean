module

public import P2.Work_rho
public import P2.Work_pint

/-!
# II.C.1: the Chebyshev correlation inequality

`main.tex` lines 3510–3516.  With `Z_i = J/(1+x_i t)`, `h = 1/(1+x_i t)`, `P = (1+μ_i t)^{-9/2}`,
the ratio `ρ = Z_i/P` is nondecreasing and `h` nonincreasing, so by the single–crossing form of
Chebyshev's inequality `(∫ Z_i h)(∫ P) ≤ (∫ Z_i)(∫ h P)`.
-/

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

variable {x : Fin 7 → ℝ}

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

end HarmonicMap
