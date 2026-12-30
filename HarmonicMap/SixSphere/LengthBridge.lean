module

public import HarmonicMap.SixSphere.LengthMoment
public import HarmonicMap.SixSphere.LengthIntegrability
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace representation of the negative moments

`main.tex` lines 3493–3516.  Writing `s^{-k}` as a one-dimensional Laplace integral and swapping the
order of integration (Tonelli), the sphere moments of `φ = (∑ x_i ξ_i²)^{1/2}` become
`χ_i = (7/2)∫₀^∞ J/(1+x_i t)`, `Γ_i = (35/32)∫₀^∞ t^{-1/2} J/(1+x_i t)`,
`ν_ij = (9/2)∫₀^∞ J/((1+x_i t)(1+x_j t))` for `i ≠ j`, and
`ν_ii = (9/2)∫₀^∞ J/(1+x_i t)²`, with `J(t) = (∏_k(1+x_k t))^{-1/2}`.
-/

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

/-- The Tonelli swap for a nonnegative sphere × `(0,∞)` integrand of the shape
`W(ξ) · t^α · (1 + t s(ξ))^{-p}` (`main.tex` lines 3493–3507). -/
theorem bridge_swap (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7)
    (W : sphere (0 : 𝔼 6) 1 → ℝ) (hWc : Continuous W) (hWnn : ∀ ξ, 0 ≤ W ξ)
    {q α : ℝ} (Mval : ℝ → ℝ)
    (hMval : ∀ t, 0 < t →
      (∫ ξ, W ξ * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q ∂(sphereMeasure (𝔼 6))) = Mval t)
    (hMint : IntegrableOn (fun t => t ^ α * Mval t) (Ioi 0)) :
    (∫ ξ, W ξ * (∫ t in Ioi (0:ℝ), t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q)
        ∂(sphereMeasure (𝔼 6)))
      = ∫ t in Ioi (0:ℝ), t ^ α * Mval t := by
  set σ := sphereMeasure (𝔼 6) with hσ
  set ν : Measure ℝ := volume.restrict (Ioi 0) with hν
  set f : sphere (0 : 𝔼 6) 1 → ℝ → ℝ :=
    fun ξ t => W ξ * (t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q) with hf
  have hscont : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => powerForm x 1 (ξ : 𝔼 6)) :=
    (contDiff_powerForm x 1).continuous.comp continuous_subtype_val
  have hpos : ∀ (t : ℝ), 0 ≤ t → ∀ ξ : sphere (0 : 𝔼 6) 1,
      (0:ℝ) < 1 + t * powerForm x 1 (ξ : 𝔼 6) := by
    intro t ht ξ
    have hs := (powerForm_sphere_bound hx hsum ξ).1
    nlinarith [mul_nonneg ht hs]
  -- measurability of the uncurried integrand
  have hmeasset : MeasurableSet ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  have hcontOn : ContinuousOn (Function.uncurry f)
      ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) := by
    have hW : ContinuousOn (fun z : sphere (0 : 𝔼 6) 1 × ℝ => W z.1)
        ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) :=
      (hWc.comp continuous_fst).continuousOn
    have htα : ContinuousOn (fun z : sphere (0 : 𝔼 6) 1 × ℝ => z.2 ^ α)
        ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) :=
      ContinuousOn.rpow_const continuous_snd.continuousOn
        (fun z hz => Or.inl (ne_of_gt (by exact hz.2)))
    have hbase : ContinuousOn (fun z : sphere (0 : 𝔼 6) 1 × ℝ =>
        (1 + z.2 * powerForm x 1 (z.1 : 𝔼 6)) ^ q)
        ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) :=
      ContinuousOn.rpow_const
        ((continuous_const.add (continuous_snd.mul (hscont.comp continuous_fst))).continuousOn)
        (fun z hz => Or.inl (ne_of_gt (hpos z.2 (le_of_lt hz.2) z.1)))
    exact hW.mul (htα.mul hbase)
  have hmeas : AEStronglyMeasurable (Function.uncurry f) (σ.prod ν) := by
    rw [show σ.prod ν = (σ.prod volume).restrict
        ((Set.univ : Set (sphere (0 : 𝔼 6) 1)) ×ˢ Set.Ioi (0:ℝ)) from by
      rw [hν, ← Measure.prod_restrict, Measure.restrict_univ]]
    exact hcontOn.aestronglyMeasurable hmeasset
  -- joint integrability via `integrable_prod_iff'`
  have hint_prod : Integrable (Function.uncurry f) (σ.prod ν) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht0 : (0:ℝ) < t := ht
      have hintt : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
          W ξ * (t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q)) σ := by
        refine integrable_sphere_of_continuous 6 _ ?_
        refine hWc.mul (continuous_const.mul (Continuous.rpow_const
          (continuous_const.add (continuous_const.mul hscont)) ?_))
        intro ξ; exact Or.inl (hpos t ht0.le ξ).ne'
      exact hintt
    · have hcongr : (fun t => ∫ ξ, ‖f ξ t‖ ∂σ) =ᵐ[ν] (fun t => t ^ α * Mval t) := by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        have ht0 : (0:ℝ) < t := ht
        have htα0 : (0:ℝ) ≤ t ^ α := (Real.rpow_nonneg ht0.le α)
        have h1 : (fun ξ => ‖f ξ t‖)
            = fun ξ : sphere (0 : 𝔼 6) 1 =>
              t ^ α * (W ξ * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q) := by
          funext ξ
          rw [hf, Real.norm_eq_abs, abs_of_nonneg]
          · ring
          · exact mul_nonneg (hWnn ξ) (mul_nonneg htα0 (Real.rpow_nonneg (hpos t ht0.le ξ).le _))
        rw [h1, integral_const_mul, hMval t ht0]
      exact (hMint.congr hcongr.symm)
  -- the swap
  have hswap := integral_integral_swap hint_prod
  -- left side: pull `W ξ` out of the `t`–integral
  have hL : (∫ ξ, (∫ t, f ξ t ∂ν) ∂σ)
      = ∫ ξ, W ξ * (∫ t in Ioi (0:ℝ), t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q) ∂σ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change (∫ t, W ξ * (t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q) ∂ν)
      = W ξ * ∫ t in Ioi (0:ℝ), t ^ α * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q
    rw [integral_const_mul]
  -- right side: pull `t^α` out of the `ξ`–integral and apply `hMval`
  have hR : (∫ t, (∫ ξ, f ξ t ∂σ) ∂ν) = ∫ t in Ioi (0:ℝ), t ^ α * Mval t := by
    rw [hν]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0:ℝ) < t := ht
    have h1 : (fun ξ => f ξ t)
        = fun ξ : sphere (0 : 𝔼 6) 1 =>
          t ^ α * (W ξ * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ q) := by
      funext ξ; rw [hf]; ring
    rw [h1, integral_const_mul, hMval t ht0]
  rw [hL, hR] at hswap
  exact hswap

/-- `φ² = s` on the sphere: `firstLength x ξ ^ 2 = powerForm x 1 ξ`. -/
theorem firstLength_sq (hx : ∀ k, 0 ≤ x k) (ξ : sphere (0 : 𝔼 6) 1) :
    firstLength x (ξ : 𝔼 6) ^ 2 = powerForm x 1 (ξ : 𝔼 6) := by
  rw [firstLength, Real.sq_sqrt (Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (sq_nonneg _))]
  simp only [powerForm, pow_one]

/-- `s = ∑ x_k ξ_k² > 0` almost everywhere on the sphere (some `x_k > 0`). -/
theorem ae_powerForm_pos (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) :
    ∀ᵐ ξ : sphere (0 : 𝔼 6) 1 ∂(sphereMeasure (𝔼 6)), 0 < powerForm x 1 (ξ : 𝔼 6) := by
  obtain ⟨k, _, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := x) (by rw [hsum]; norm_num)
  have hk : 0 < x k := (hx k).lt_of_ne (Ne.symm hk0)
  filter_upwards [ae_coord_ne_zero (d := 6) k] with ξ hξk
  simp only [powerForm, pow_one]
  refine Finset.sum_pos' (fun j _ => mul_nonneg (hx j) (sq_nonneg _)) ⟨k, Finset.mem_univ k, ?_⟩
  exact mul_pos hk ((sq_nonneg ((ξ : 𝔼 6) k)).lt_of_ne (Ne.symm (pow_ne_zero 2 hξk)))

/-- `∫₀^∞ (1 + t s)^{-9/2} dt = 2/(7s)` for `s > 0`. -/
theorem inner9 {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), t ^ (0:ℝ) * (1 + t * s) ^ (-(9:ℝ)/2)) = 2 / (7 * s) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t _ => by rw [Real.rpow_zero, one_mul, mul_comm t s])]
  exact tInt9 hs

/-- `∫₀^∞ t^{-1/2}(1 + t s)^{-9/2} dt = (32/35) s^{-1/2}` for `s > 0`. -/
theorem innerHalf9 {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (1 + t * s) ^ (-(9:ℝ)/2)) = 32 / 35 * s ^ (-(1:ℝ)/2) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t _ => by rw [mul_comm t s])]
  exact tIntHalf9 hs

/-- `∫₀^∞ (1 + t s)^{-11/2} dt = 2/(9s)` for `s > 0`. -/
theorem inner11 {s : ℝ} (hs : 0 < s) :
    (∫ t in Ioi (0:ℝ), t ^ (0:ℝ) * (1 + t * s) ^ (-(11:ℝ)/2)) = 2 / (9 * s) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
    (fun t _ => by rw [Real.rpow_zero, one_mul, mul_comm t s])]
  exact tInt11 hs

/-- `∫_ξ ξ_i² (1+ts)^{-9/2} = J/(7(1+x_i t))` for `t > 0` (L1 rearranged). -/
private theorem momentSq9 (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t)
    (i : Fin 7) :
    (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)
        ∂(sphereMeasure (𝔼 6)))
      = jKer x t / (1 + x i * t) / 7 := by
  have h := iKer_moment2 hx hsum ht i
  rw [eq_div_iff (by norm_num : (7:ℝ) ≠ 0)]; linarith [h]

/-- (`main.tex` lines 3493–3507): `χ_i = (7/2) ∫₀^∞ J(t)/(1 + x_i t) dt`. -/
theorem bridgeChi (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.51) (i : Fin 7) :
    lengthChi x i = (7/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hWc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2) :=
    ((EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val).pow 2
  have hMval : ∀ t, 0 < t →
      (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ)
        = jKer x t / (1 + x i * t) / 7 := fun t ht => momentSq9 hx hsum ht i
  have hMint : IntegrableOn (fun t => t ^ (0:ℝ) * (jKer x t / (1 + x i * t) / 7)) (Ioi 0) := by
    refine ((integrable_jKerDiv1 hx hsum hd i).div_const 7).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.rpow_zero, one_mul]
  have hbr := bridge_swap hx hsum (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2) hWc
    (fun ξ => sq_nonneg _) (q := -(9:ℝ)/2) (α := 0) _ hMval hMint
  -- right side
  have hRHS : (∫ t in Ioi (0:ℝ), t ^ (0:ℝ) * (jKer x t / (1 + x i * t) / 7))
      = (∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t)) / 7 := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => by rw [Real.rpow_zero, one_mul])
  -- left side
  have hLHS : (∫ ξ, (ξ : 𝔼 6) i ^ 2
        * (∫ t in Ioi (0:ℝ), t ^ (0:ℝ) * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) ∂σ)
      = (2/7) * (lengthChi x i / 7) := by
    rw [show lengthChi x i / 7 = ∫ ξ, (ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2 ∂σ from by
      rw [lengthChi]; ring, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_powerForm_pos hx hsum] with ξ hξ
    rw [inner9 hξ, firstLength_sq hx ξ]
    field_simp
  rw [hLHS, hRHS] at hbr
  linarith [hbr]

/-- (`main.tex` lines 3493–3507): `Γ_i = (35/32) ∫₀^∞ t^{-1/2} J(t)/(1 + x_i t) dt`. -/
theorem bridgeGamma (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.51) (i : Fin 7) :
    lengthGamma x i = (35/32) * ∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (jKer x t / (1 + x i * t)) := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hWc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2) :=
    ((EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val).pow 2
  have hMval : ∀ t, 0 < t →
      (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2) ∂σ)
        = jKer x t / (1 + x i * t) / 7 := fun t ht => momentSq9 hx hsum ht i
  have hMint : IntegrableOn
      (fun t => t ^ (-(1:ℝ)/2) * (jKer x t / (1 + x i * t) / 7)) (Ioi 0) := by
    refine ((integrable_jKerSqrtDiv1 hx hsum hd i).div_const 7).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [mul_div_assoc]
  have hbr := bridge_swap hx hsum (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2) hWc
    (fun ξ => sq_nonneg _) (q := -(9:ℝ)/2) (α := -(1:ℝ)/2) _ hMval hMint
  have hRHS : (∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (jKer x t / (1 + x i * t) / 7))
      = (∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2) * (jKer x t / (1 + x i * t))) / 7 := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => by rw [mul_div_assoc])
  have hLHS : (∫ ξ, (ξ : 𝔼 6) i ^ 2
        * (∫ t in Ioi (0:ℝ), t ^ (-(1:ℝ)/2)
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(9:ℝ)/2)) ∂σ)
      = (32/35) * (lengthGamma x i / 7) := by
    rw [show lengthGamma x i / 7 = ∫ ξ, (ξ : 𝔼 6) i ^ 2 / firstLength x (ξ : 𝔼 6) ∂σ from by
      rw [lengthGamma]; ring, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_powerForm_pos hx hsum] with ξ hξ
    rw [innerHalf9 hξ]
    have hflnn : 0 ≤ firstLength x (ξ : 𝔼 6) := by rw [firstLength]; exact Real.sqrt_nonneg _
    have hsqrt : powerForm x 1 (ξ : 𝔼 6) ^ (-(1:ℝ)/2) = (firstLength x (ξ : 𝔼 6))⁻¹ := by
      rw [show (-(1:ℝ)/2) = -((1:ℝ)/2) by ring, Real.rpow_neg hξ.le, ← Real.sqrt_eq_rpow,
        ← firstLength_sq hx ξ, Real.sqrt_sq hflnn]
    rw [hsqrt]
    ring
  rw [hLHS, hRHS] at hbr
  linarith [hbr]

/-- `∫_ξ ξ_i² ξ_j² (1+ts)^{-11/2} = J/(63(1+x_i t)(1+x_j t))` for `t > 0`, `i ≠ j`. -/
private theorem momentSq11_ne (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t)
    {i j : Fin 7} (hij : i ≠ j) :
    (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)
        ∂(sphereMeasure (𝔼 6)))
      = jKer x t / ((1 + x i * t) * (1 + x j * t)) / 63 := by
  have h := moment4_ne hx hsum ht hij
  rw [eq_div_iff (by norm_num : (63:ℝ) ≠ 0)]; linarith [h]

/-- `∫_ξ ξ_i⁴ (1+ts)^{-11/2} = J/(21(1+x_i t)²)` for `t > 0`. -/
private theorem momentSq11_diag (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) {t : ℝ} (ht : 0 < t)
    (i : Fin 7) :
    (∫ ξ, (ξ : 𝔼 6) i ^ 4 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)
        ∂(sphereMeasure (𝔼 6)))
      = jKer x t / (1 + x i * t) ^ 2 / 21 := by
  have h := moment4_diag hx hsum ht i
  rw [eq_div_iff (by norm_num : (21:ℝ) ≠ 0)]; linarith [h]

/-- (`main.tex` lines 3511–3513) Off the diagonal: `ν_{ij} = (9/2) ∫₀^∞ J/((1+x_i t)(1+x_j t))`. -/
theorem bridgeNu (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.51)
    {i j : Fin 7} (hij : i ≠ j) :
    lengthNu x i j = (9/2) * ∫ t in Ioi (0:ℝ), jKer x t / ((1 + x i * t) * (1 + x j * t)) := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hWc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2) :=
    (((EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val).pow 2).mul
      (((EuclideanSpace.proj j : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val).pow 2)
  have hMval : ∀ t, 0 < t →
      (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
          * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) ∂σ)
        = jKer x t / ((1 + x i * t) * (1 + x j * t)) / 63 :=
    fun t ht => momentSq11_ne hx hsum ht hij
  have hMint : IntegrableOn
      (fun t => t ^ (0:ℝ) * (jKer x t / ((1 + x i * t) * (1 + x j * t)) / 63)) (Ioi 0) := by
    refine ((integrable_jKerDiv2 hx hsum hd i j).div_const 63).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.rpow_zero, one_mul]
  have hbr := bridge_swap hx hsum (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2)
    hWc (fun ξ => by positivity) (q := -(11:ℝ)/2) (α := 0) _ hMval hMint
  have hRHS : (∫ t in Ioi (0:ℝ), t ^ (0:ℝ) * (jKer x t / ((1 + x i * t) * (1 + x j * t)) / 63))
      = (∫ t in Ioi (0:ℝ), jKer x t / ((1 + x i * t) * (1 + x j * t))) / 63 := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => by rw [Real.rpow_zero, one_mul])
  have hLHS : (∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2
        * (∫ t in Ioi (0:ℝ), t ^ (0:ℝ) * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) ∂σ)
      = (2/9) * (lengthNu x i j / 63) := by
    rw [show lengthNu x i j / 63
        = ∫ ξ, (ξ : 𝔼 6) i ^ 2 * (ξ : 𝔼 6) j ^ 2 / firstLength x (ξ : 𝔼 6) ^ 2 ∂σ from by
      rw [lengthNu]; ring, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_powerForm_pos hx hsum] with ξ hξ
    rw [inner11 hξ, firstLength_sq hx ξ]
    field_simp
  rw [hLHS, hRHS] at hbr
  linarith [hbr]

/-- (`main.tex` lines 3511–3513) On the diagonal: `21 ∫_S ξ_i⁴/φ² = (9/2) ∫₀^∞ J/(1+x_i t)²`. -/
theorem bridgeNuDiag (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.51) (i : Fin 7) :
    21 * (∫ ξ, (ξ : 𝔼 6) i ^ 4 / firstLength x (ξ : 𝔼 6) ^ 2 ∂(sphereMeasure (𝔼 6)))
      = (9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2 := by
  set σ := sphereMeasure (𝔼 6) with hσ
  have hWc : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 4) :=
    ((EuclideanSpace.proj i : (𝔼 6) →L[ℝ] ℝ).continuous.comp continuous_subtype_val).pow 4
  have hMval : ∀ t, 0 < t →
      (∫ ξ, (ξ : 𝔼 6) i ^ 4 * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2) ∂σ)
        = jKer x t / (1 + x i * t) ^ 2 / 21 :=
    fun t ht => momentSq11_diag hx hsum ht i
  have hMint : IntegrableOn
      (fun t => t ^ (0:ℝ) * (jKer x t / (1 + x i * t) ^ 2 / 21)) (Ioi 0) := by
    refine ((integrable_jKerDiag hx hsum hd i).div_const 21).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.rpow_zero, one_mul]
  have hbr := bridge_swap hx hsum (fun ξ : sphere (0 : 𝔼 6) 1 => (ξ : 𝔼 6) i ^ 4)
    hWc (fun ξ => by positivity) (q := -(11:ℝ)/2) (α := 0) _ hMval hMint
  have hRHS : (∫ t in Ioi (0:ℝ), t ^ (0:ℝ) * (jKer x t / (1 + x i * t) ^ 2 / 21))
      = (∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2) / 21 := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => by rw [Real.rpow_zero, one_mul])
  have hLHS : (∫ ξ, (ξ : 𝔼 6) i ^ 4
        * (∫ t in Ioi (0:ℝ), t ^ (0:ℝ) * (1 + t * powerForm x 1 (ξ : 𝔼 6)) ^ (-(11:ℝ)/2)) ∂σ)
      = (2/9) * (∫ ξ, (ξ : 𝔼 6) i ^ 4 / firstLength x (ξ : 𝔼 6) ^ 2 ∂σ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_powerForm_pos hx hsum] with ξ hξ
    rw [inner11 hξ, firstLength_sq hx ξ]
    field_simp
  rw [hLHS, hRHS] at hbr
  linarith [hbr]

end HarmonicMap
