module

public import P2.Work_br0
public import P2.Work_integ

/-!
# II.C.1: Laplace representations of `χ_i` and `Γ_i`

`main.tex` lines 3493–3516 (C1, C2).  Using `1/s = (7/2)∫₀^∞ (1+ts)^{-9/2} dt`,
`1/√s = (35/32)∫₀^∞ t^{-1/2}(1+ts)^{-9/2} dt`, L1 and the Tonelli swap:
`χ_i = (7/2) ∫₀^∞ J/(1 + x_i t)`, `Γ_i = (35/32) ∫₀^∞ t^{-1/2} J/(1 + x_i t)`.
-/

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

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

/-- **C1** (`main.tex` line 3516): `χ_i = (7/2) ∫₀^∞ J(t)/(1 + x_i t) dt`. -/
theorem bridgeChi (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35) (i : Fin 7) :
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

/-- **C2** (`main.tex` line 3516): `Γ_i = (35/32) ∫₀^∞ t^{-1/2} J(t)/(1 + x_i t) dt`. -/
theorem bridgeGamma (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35) (i : Fin 7) :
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

end HarmonicMap
