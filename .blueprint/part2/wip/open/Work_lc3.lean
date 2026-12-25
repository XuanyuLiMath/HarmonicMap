module

public import P2.LengthLaplace
public import P2.Work_br2
public import P2.Work_cs
public import P2.Work_corr
public import P2.Work_qb
public import P2.Work_tang

/-!
# II.C.1: the three measure–theoretic comparisons (assembly test)

Assembles `lengthGamma_pos`, `lengthNuDiag_le`, `lengthNu_le_sqrt` from the Laplace bridges, the
AM–GM tangent bound, the Chebyshev correlation and the Q–bound.  (`lengthChi_le` is the
reverse–Hölder lemma, built separately.)
-/

open MeasureTheory Real Filter Topology Set

@[expose] public section

namespace HarmonicMap

/-- `ν_ii = 21 ∫ ξ_i⁴ / φ²` (`main.tex` line 3466). -/
noncomputable def lengthNuDiag (x : Fin 7 → ℝ) (i : Fin 7) : ℝ :=
  21 * ∫ ξ, (ξ : EuclideanSpace ℝ (Fin 7)) i ^ 4 / firstLength x ξ ^ 2
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin 7)))

variable {x : Fin 7 → ℝ}

/-- `ν_ii ≥ 0`. -/
theorem lengthNuDiag_nonneg (i : Fin 7) : 0 ≤ lengthNuDiag x i := by
  rw [lengthNuDiag]
  refine mul_nonneg (by norm_num) (integral_nonneg (fun ξ => ?_))
  exact div_nonneg (by positivity) (sq_nonneg _)

/-- `ν_ij ≥ 0`. -/
theorem lengthNu_nonneg (i j : Fin 7) : 0 ≤ lengthNu x i j := by
  rw [lengthNu]
  refine mul_nonneg (by norm_num) (integral_nonneg (fun ξ => ?_))
  exact div_nonneg (by positivity) (sq_nonneg _)

/-- `χ_i ≥ 0`. -/
theorem lengthChi_nonneg (i : Fin 7) : 0 ≤ lengthChi x i := by
  rw [lengthChi]
  refine mul_nonneg (by norm_num) (integral_nonneg (fun ξ => ?_))
  exact div_nonneg (sq_nonneg _) (sq_nonneg _)

/-- (E.IM, positivity) `Γ_i > 0`. -/
theorem lengthGamma_pos (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1.35) (i : Fin 7) : 0 < lengthGamma x i :=
  lengthGamma_pos_lap hx hsum hd i

/-- (E.IM, Cauchy) `ν_ij ≤ √ν_ii·√ν_jj` for `i ≠ j`. -/
theorem lengthNu_le_sqrt (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1.35) (i j : Fin 7) (hij : i ≠ j) :
    lengthNu x i j ≤ Real.sqrt (lengthNuDiag x i) * Real.sqrt (lengthNuDiag x j) := by
  have hnu := bridgeNu hx hsum hd hij
  have hdi : lengthNuDiag x i
      = (9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2 := by
    rw [lengthNuDiag]; exact bridgeNuDiag hx hsum hd i
  have hdj : lengthNuDiag x j
      = (9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x j * t) ^ 2 := by
    rw [lengthNuDiag]; exact bridgeNuDiag hx hsum hd j
  have hsq := lengthNu_sq_le hx hsum hd i j
  rw [← hnu, ← hdi, ← hdj] at hsq
  rw [← Real.sqrt_mul (lengthNuDiag_nonneg i)]
  exact (Real.le_sqrt (lengthNu_nonneg i j) (mul_nonneg (lengthNuDiag_nonneg i)
    (lengthNuDiag_nonneg j))).mpr hsq

/-- `ν_ii · μ_i ≤ b(x_i) · χ_i` (`main.tex` lines 3510–3516). -/
theorem lengthNuDiag_mu_le (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1.35) (i : Fin 7) :
    lengthNuDiag x i * ((7 + 2 * x i) / 9) ≤ bVal (x i) * lengthChi x i := by
  set μ : ℝ := (7 + 2 * x i) / 9 with hμdef
  have hμpos : 0 < μ := by rw [hμdef]; have := hx i; positivity
  have hND : lengthNuDiag x i = (9/2) * ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2 := by
    rw [lengthNuDiag]; exact bridgeNuDiag hx hsum hd i
  have hchi := bridgeChi hx hsum hd i
  set I1 := ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) with hI1
  set I2 := ∫ t in Ioi (0:ℝ), jKer x t / (1 + x i * t) ^ 2 with hI2
  have hI1nn : 0 ≤ I1 := by
    rw [hI1]; refine setIntegral_nonneg measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0:ℝ) < t := ht
    exact div_nonneg (jKer_nonneg x t) (by nlinarith [mul_nonneg (hx i) ht0.le])
  rw [hND, hchi]
  rcases (hx i).eq_or_lt with h0 | hpos
  · -- `x_i = 0`: `(9/2)I2 · (7/9) = (7/2)I1 = b(0) χ_i`
    have hbv0 : bVal (x i) = 1 := by rw [bVal, ← h0]; norm_num
    have hI12 : I2 = I1 := by
      rw [hI2, hI1]; refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      rw [← h0]; norm_num
    rw [hbv0, hI12, hμdef, ← h0]; exact le_of_eq (by ring)
  · -- `x_i > 0`: correlation + Q–bound
    have hI4 : (∫ t in Ioi (0:ℝ), (1 + μ * t) ^ (-(9:ℝ)/2)) = 2 / (7 * μ) := tInt9 hμpos
    have hcorr := chebyshev_corr hx hsum hd i hpos
    have hqb := qbound hx i hpos
    rw [← hμdef] at hcorr hqb
    rw [hI4] at hcorr
    have hI4pos : (0:ℝ) < 2 / (7 * μ) := by positivity
    -- `I2 ≤ I1 · 7(7+4x_i)/(49+50x_i)`
    have hI2bd : I2 ≤ I1 * (7 * (7 + 4 * x i) / (49 + 50 * x i)) := by
      have hstep : I2 * (2 / (7 * μ))
          ≤ I1 * (2 * (7 + 4 * x i) / ((49 + 50 * x i) * μ)) :=
        le_trans hcorr (mul_le_mul_of_nonneg_left hqb hI1nn)
      have h50 : (0:ℝ) < 49 + 50 * x i := by have := hx i; positivity
      rw [← le_div_iff₀ hI4pos] at hstep
      refine hstep.trans (le_of_eq ?_)
      rw [hμdef]; field_simp
    -- `(9/2) I2 · μ ≤ b(x_i) · (7/2) I1`
    have hbval : bVal (x i) = (49 + 42 * x i + 8 * (x i) ^ 2) / (49 + 50 * x i) := by
      rw [bVal]; have := hx i; field_simp; ring
    have h50 : (0:ℝ) < 49 + 50 * x i := by have := hx i; positivity
    rw [hbval]
    have hfin : (9/2) * μ * (I1 * (7 * (7 + 4 * x i) / (49 + 50 * x i)))
        = (49 + 42 * x i + 8 * (x i) ^ 2) / (49 + 50 * x i) * (7/2 * I1) := by
      rw [hμdef]; field_simp; ring
    calc (9/2) * I2 * μ
        ≤ (9/2) * μ * (I1 * (7 * (7 + 4 * x i) / (49 + 50 * x i))) := by
          nlinarith [hI2bd, hμpos, mul_nonneg (le_of_lt hμpos) hI1nn]
      _ = (49 + 42 * x i + 8 * (x i) ^ 2) / (49 + 50 * x i) * (7/2 * I1) := hfin

/-- (E.IM, diagonal) `ν_ii ≤ b(x_i)·χ_i·Γ_i²`. -/
theorem lengthNuDiag_le (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = 7)
    (hd : spread x ≤ 1.35) (i : Fin 7) :
    lengthNuDiag x i ≤ bVal (x i) * lengthChi x i * lengthGamma x i ^ 2 := by
  have hμpos : (0:ℝ) < (7 + 2 * x i) / 9 := by have := hx i; positivity
  have hNμ := lengthNuDiag_mu_le hx hsum hd i
  have htan := lengthGamma_tangent hx hsum hd i
  have hchinn := lengthChi_nonneg (x := x) i
  have hbvpos : 0 < bVal (x i) := by
    have hxi := hx i
    rw [show bVal (x i) = (8 * (x i) ^ 2 + 42 * x i + 49) / (49 + 50 * x i) by
      rw [bVal]; field_simp; ring]
    exact div_pos (by nlinarith [sq_nonneg (x i)]) (by linarith)
  have hNnn := lengthNuDiag_nonneg (x := x) i
  nlinarith [hNμ, htan, hchinn, hbvpos, hNnn, hμpos,
    mul_nonneg (mul_nonneg hbvpos.le hchinn)
      (by linarith [htan] : (0:ℝ) ≤ (7 + 2 * x i) / 9 * lengthGamma x i ^ 2 - 1)]

end HarmonicMap
