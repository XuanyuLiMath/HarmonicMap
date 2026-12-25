module

public import P2.Work_br

/-!
# II.C.1: Laplace representations of `ν_{ij}` and `ν_{ii}`

`main.tex` lines 3510–3516 (C3).  Using `1/s = (9/2)∫₀^∞ (1+ts)^{-11/2} dt`, L2 and the Tonelli
swap: `ν_{ij} = (9/2) ∫₀^∞ J/((1+x_i t)(1+x_j t))` for `i ≠ j`, and
`21 ∫_S ξ_i⁴/φ² = (9/2) ∫₀^∞ J/(1+x_i t)²` (the diagonal `N_i`).
-/

open MeasureTheory Real Filter Topology Set Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {x : Fin 7 → ℝ}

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

/-- **C3, off–diagonal** (`main.tex` line 3516): `ν_{ij} = (9/2) ∫₀^∞ J/((1+x_i t)(1+x_j t))`. -/
theorem bridgeNu (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35)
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

/-- **C3, diagonal** (`main.tex` line 3516): `21 ∫_S ξ_i⁴/φ² = (9/2) ∫₀^∞ J/(1+x_i t)²`. -/
theorem bridgeNuDiag (hx : ∀ k, 0 ≤ x k) (hsum : ∑ k, x k = 7) (hd : spread x ≤ 1.35) (i : Fin 7) :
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
