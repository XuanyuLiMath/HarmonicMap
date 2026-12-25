module

public import HarmonicMap.SixSphere.StressScalar
public import HarmonicMap.SixSphere.LengthMoments

/-!
# The mean and the variance in the comparison of the stress test

`main.tex` lines 2100–2160 and 2270–2288. For the two weights `β = .28` and `β = .39` of the stress
test: the coefficient of the mean after its costs, the vanishing of the projection cost, the radius
`r_φ` in `[.85, 1]`, the cost of the variance, and the bound for the cross term of `V` and the
diagonal correction.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- The coefficient of the mean for the stress test, in closed form. -/
theorem stress_meanCoeff_eq (β : ℝ) (D : SixHarmonics) :
    (stressCore β D).meanCoeff = -24 * (stressCore β D).H - 1.8 - 6 * (stressCore β D).G
      + 23.0496 * β + β * (3.1 * (596.75 / (13.75 - 5 * D.t) - 21)
        - 15.015625 * (1 + 7 * D.w) + 4598.53515625 * (D.z * D.eStar) / (13.75 - 5 * D.t)) := by
  simp only [Core.meanCoeff, Core.L₀, stressCore, stressParams, stressTest, TestCoeffs.Pc,
    TestCoeffs.C₁, TestCoeffs.Yc, TestCoeffs.A', TestCoeffs.Dp, TestCoeffs.Dc]
  ring

private theorem stress_meanCoeff_ge_row1 {D : SixHarmonics} (h1 : D.toSixScalars.InitialBounds)
    (h13 : D.toSixScalars.ReducedBounds) (hgap : 8 * (1 - D.B - D.s) ≤ D.t + 6 * D.B) :
    0.1148 * (0.28 : ℝ) + 0 ≤ (stressCore 0.28 D).meanCoeff - (stressCore 0.28 D).P.κ * D.t * D.R₀
      - (stressCore 0.28 D).P.σ - (stressCore 0.28 D).P.β * (stressCore 0.28 D).P.cE := by
  obtain ⟨hz0, hzlt, _, _, heStar0, hze0, hze_le, _, hw0, _, _, htle, htB, hteB, hBze, hspread0,
    hspreadlt, _, _, _⟩ := stress_scalar_bounds h1 h13 hgap
  obtain ⟨hG, hH, _, _, _, _, _, _, _, _, _⟩ := stressCore_fields 0.28 D
  have ht0 : 0 < D.t := h1.t_pos
  have hDppos : (0 : ℝ) < 13.75 - 5 * D.t := by nlinarith [htle, hzlt]
  have h596 : 43.4 * (1 + 4 / 11 * D.t) ≤ 596.75 / (13.75 - 5 * D.t) := by
    rw [le_div_iff₀ hDppos]; nlinarith [sq_nonneg D.t]
  have h4598 : 334.4 * (D.z * D.eStar) ≤ 4598.53515625 * (D.z * D.eStar) / (13.75 - 5 * D.t) := by
    rw [le_div_iff₀ hDppos]
    nlinarith [mul_nonneg hze0 (show (0 : ℝ) ≤ 1.53515625 + 1672 * D.t by linarith [ht0.le])]
  have hR0 : D.t * D.R₀ = D.t + 6 * D.B := by rw [SixScalars.R₀]; linear_combination 6 * hteB
  have hwub : D.w < 0.0463 := h13.w_lt
  have hmin0 : (0 : ℝ) ≤ min (D.x 6) 0.16 := le_min (h1.x_nonneg 6) (by norm_num)
  have hmin16 : min (D.x 6) 0.16 ≤ 0.16 := min_le_right _ _
  rw [stress_meanCoeff_eq, hG, hH]
  simp only [stressParams, stressCore]
  linarith [h596, h4598, hR0, hz0, hzlt, hw0, hwub, heStar0, hze0, hze_le, htB, hBze, hspread0,
    hspreadlt, htle, hmin0, hmin16, h1.B_nonneg]

private theorem stress_meanCoeff_ge_row2 {D : SixHarmonics} (h1 : D.toSixScalars.InitialBounds)
    (h13 : D.toSixScalars.ReducedBounds) (hgap : 8 * (1 - D.B - D.s) ≤ D.t + 6 * D.B) :
    0.1148 * (0.39 : ℝ) + 4 ≤ (stressCore 0.39 D).meanCoeff - (stressCore 0.39 D).P.κ * D.t * D.R₀
      - (stressCore 0.39 D).P.σ - (stressCore 0.39 D).P.β * (stressCore 0.39 D).P.cE := by
  obtain ⟨hz0, hzlt, _, _, heStar0, hze0, hze_le, _, hw0, _, _, htle, htB, hteB, hBze, hspread0,
    hspreadlt, _, _, _⟩ := stress_scalar_bounds h1 h13 hgap
  obtain ⟨hG, hH, _, _, _, _, _, _, _, _, _⟩ := stressCore_fields 0.39 D
  have ht0 : 0 < D.t := h1.t_pos
  have hDppos : (0 : ℝ) < 13.75 - 5 * D.t := by nlinarith [htle, hzlt]
  have h596 : 43.4 * (1 + 4 / 11 * D.t) ≤ 596.75 / (13.75 - 5 * D.t) := by
    rw [le_div_iff₀ hDppos]; nlinarith [sq_nonneg D.t]
  have h4598 : 334.4 * (D.z * D.eStar) ≤ 4598.53515625 * (D.z * D.eStar) / (13.75 - 5 * D.t) := by
    rw [le_div_iff₀ hDppos]
    nlinarith [mul_nonneg hze0 (show (0 : ℝ) ≤ 1.53515625 + 1672 * D.t by linarith [ht0.le])]
  have hR0 : D.t * D.R₀ = D.t + 6 * D.B := by rw [SixScalars.R₀]; linear_combination 6 * hteB
  have hwub : D.w < 0.0463 := h13.w_lt
  have hmin0 : (0 : ℝ) ≤ min (D.x 6) 0.16 := le_min (h1.x_nonneg 6) (by norm_num)
  have hmin16 : min (D.x 6) 0.16 ≤ 0.16 := min_le_right _ _
  rw [stress_meanCoeff_eq, hG, hH]
  simp only [stressParams, stressCore]
  linarith [h596, h4598, hR0, hz0, hzlt, hw0, hwub, heStar0, hze0, hze_le, htB, hBze, hspread0,
    hspreadlt, htle, hmin0, hmin16, h1.B_nonneg]

/-- (`main.tex` lines 2167–2178) The coefficient of the mean after its own costs, for the
two rows (`β = .28`, `Ke = 0` and `β = .39`, `Ke = 4`). -/
theorem stress_meanCoeff_ge {D : SixHarmonics} (h1 : D.toSixScalars.InitialBounds)
    (h13 : D.toSixScalars.ReducedBounds) (hgap : 8 * (1 - D.B - D.s) ≤ D.t + 6 * D.B)
    {β Ke : ℝ} (hβ : β = 0.28 ∧ Ke = 0 ∨ β = 0.39 ∧ Ke = 4) :
    0.1148 * β + Ke ≤ (stressCore β D).meanCoeff - (stressCore β D).P.κ * D.t * D.R₀
      - (stressCore β D).P.σ - (stressCore β D).P.β * (stressCore β D).P.cE := by
  rcases hβ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact stress_meanCoeff_ge_row1 h1 h13 hgap
  · exact stress_meanCoeff_ge_row2 h1 h13 hgap

private theorem stress_paid_aux {G v β : ℝ} (hβ : β = 0.28 ∨ β = 0.39)
    (hGlo : 0.36 + β * (0.958632 - 2607 / 280 * (0.08 * 0.16)) ≤ G) (hv1 : v ≤ 1) :
    12.225024 * β ≤ G / 0.082 - (65.1 * β) ^ 2 * v / (32 * (36 * β)) - β * 1.25
    ∧ 16.3 * β ≤ G / 0.082 - (65.1 * β) ^ 2 * v / (32 * (36 * β)) - β * 1.25
    ∧ 0 ≤ G / 0.082 - (65.1 * β) ^ 2 * v / (32 * (36 * β)) := by
  rcases hβ with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0)
          (by norm_num : (32 * (36 * 0.28) : ℝ) ≠ 0),
        le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.28)))]
      nlinarith [hGlo, hv1]
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0)
          (by norm_num : (32 * (36 * 0.28) : ℝ) ≠ 0),
        le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.28)))]
      nlinarith [hGlo, hv1]
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0)
          (by norm_num : (32 * (36 * 0.28) : ℝ) ≠ 0),
        le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.28)))]
      nlinarith [hGlo, hv1]
  · refine ⟨?_, ?_, ?_⟩
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0)
          (by norm_num : (32 * (36 * 0.39) : ℝ) ≠ 0),
        le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.39)))]
      nlinarith [hGlo, hv1]
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0)
          (by norm_num : (32 * (36 * 0.39) : ℝ) ≠ 0),
        le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.39)))]
      nlinarith [hGlo, hv1]
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0)
          (by norm_num : (32 * (36 * 0.39) : ℝ) ≠ 0),
        le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.39)))]
      nlinarith [hGlo, hv1]

/-- (`main.tex` lines 2150–2160) For the eight-column test the projection cost `𝒟` vanishes
and the absorption condition (E.ID) `G / C ≥ L_c² v_* / (32 κ)` holds. -/
theorem stress_projectionCost_paid {D : SixHarmonics}
    (hv1 : D.vStar ≤ 1) {β : ℝ} (hβ : β = 0.28 ∨ β = 0.39) :
    (stressCore β D).projectionCost = 0 ∧ 0 ≤ (stressCore β D).G / (stressCore β D).P.C
      - (stressCore β D).Lc ^ 2 * D.vStar / (32 * (stressCore β D).P.κ) := by
  obtain ⟨hG, _, _, _, hLc, _, hDH, _, _, _, _⟩ := stressCore_fields β D
  have hmin16 : min (D.x 6) 0.16 ≤ 0.16 := min_le_right _ _
  have hβpos : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  have hGlo : 0.36 + β * (0.958632 - 2607 / 280 * (0.08 * 0.16)) ≤ (stressCore β D).G := by
    rw [hG]
    nlinarith [mul_nonneg hβpos.le (show (0:ℝ) ≤ 0.16 - min (D.x 6) 0.16 by linarith [hmin16])]
  obtain ⟨hDHd, hDFd, hpaid⟩ := stress_paid_aux hβ hGlo hv1
  have hC : (stressCore β D).P.C = 0.082 := rfl
  have hκ : (stressCore β D).P.κ = 36 * β := rfl
  have hvS : (stressCore β D).D.vStar = D.vStar := rfl
  have hPβ : (stressCore β D).P.β = β := rfl
  have hcD : (stressCore β D).P.cD = 1.25 := rfl
  have hDF : (stressCore β D).P.DF = 16.3 * β := rfl
  have hD0eq : (stressCore β D).D₀
      = (stressCore β D).G / 0.082 - (65.1 * β) ^ 2 * D.vStar / (32 * (36 * β)) - β * 1.25 := by
    simp only [Core.D₀, hC, hκ, hvS, hPβ, hcD, hLc]
  have hpaid' : 0 ≤ (stressCore β D).G / (stressCore β D).P.C
      - (stressCore β D).Lc ^ 2 * D.vStar / (32 * (stressCore β D).P.κ) := by
    rw [hC, hLc, hκ]; exact hpaid
  refine ⟨?_, hpaid'⟩
  have hDHle : (stressCore β D).DH ≤ (stressCore β D).D₀ := by rw [hD0eq, hDH]; exact hDHd
  have hDFle : (stressCore β D).P.DF ≤ (stressCore β D).D₀ := by rw [hD0eq, hDF]; exact hDFd
  have hmax1 : max 0 ((stressCore β D).DH - (stressCore β D).D₀) = 0 :=
    max_eq_left (by linarith [hDHle])
  have hmax2 : max 0 ((stressCore β D).P.DF - max (stressCore β D).D₀ (stressCore β D).DH) = 0 :=
    max_eq_left (by linarith [hDFle, le_max_left (stressCore β D).D₀ (stressCore β D).DH])
  simp only [Core.projectionCost, hmax1, hmax2, zero_div, zero_mul, mul_zero, add_zero]

private theorem stress_rφ_aux {G μ α dd β : ℝ} (hβ : β = 0.28 ∨ β = 0.39)
    (hGlo : 0.36 + β * (0.958632 - 2607 / 280 * (0.08 * 0.16)) ≤ G) (hGhi : G ≤ 0.36 + β * 0.958632)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hαμ : 1 ≤ α * μ) (hα_hi : α ≤ 1 + dd / 9)
    (hd : dd ≤ 0.20) :
    0.85 ≤ (28 * G * μ + 65.1 * β * α) / (2 * (19.7568 * β + 16 * G + 5.4))
      ∧ (28 * G * μ + 65.1 * β * α) / (2 * (19.7568 * β + 16 * G + 5.4)) ≤ 1 := by
  have hβpos : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  have hG0 : 0 ≤ G := by nlinarith [hGlo, hβpos]
  have h28G0 : 0 ≤ 28 * G := mul_nonneg (by norm_num) hG0
  have hWpos2 : (0 : ℝ) < 2 * (19.7568 * β + 16 * G + 5.4) := by nlinarith [hG0, hβpos]
  have hb : 0 ≤ 65.1 * β - 28 * G := by rcases hβ with rfl | rfl <;> nlinarith [hGhi]
  have hLc28 : 0 ≤ 65.1 * β - 28 * G * μ :=
    by have ha : 0 ≤ 28 * G * (1 - μ) := mul_nonneg h28G0 (by linarith [hμ1]); linarith [ha, hb]
  have hGW : 0 ≤ 28 * G + 65.1 * β - 1.7 * (19.7568 * β + 16 * G + 5.4) := by
    rcases hβ with rfl | rfl <;> nlinarith [hGlo]
  have hGW2 : 0 ≤ 2 * (19.7568 * β + 16 * G + 5.4) - 28 * G - 65.1 * β * (1 + dd / 9) := by
    rcases hβ with rfl | rfl <;> nlinarith [hGlo, hd, hβpos]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hWpos2]
    have hP1 : 0 ≤ 65.1 * β * (α * μ - 1) :=
      mul_nonneg (mul_nonneg (by norm_num) hβpos.le) (by linarith [hαμ])
    have hP2 : 0 ≤ (1 - μ) * (65.1 * β - 28 * G * μ) := mul_nonneg (by linarith [hμ1]) hLc28
    have hP3 : 0 ≤ μ * (28 * G + 65.1 * β - 1.7 * (19.7568 * β + 16 * G + 5.4)) :=
      mul_nonneg hμ0.le hGW
    have hmul : μ * (0.85 * (2 * (19.7568 * β + 16 * G + 5.4)))
        ≤ μ * (28 * G * μ + 65.1 * β * α) := by
      have hid : μ * (28 * G * μ + 65.1 * β * α) - μ * (0.85 * (2 * (19.7568 * β + 16 * G + 5.4)))
          = 65.1 * β * (α * μ - 1) + (1 - μ) * (65.1 * β - 28 * G * μ)
            + μ * (28 * G + 65.1 * β - 1.7 * (19.7568 * β + 16 * G + 5.4)) := by ring
      rw [← sub_nonneg, hid]; exact add_nonneg (add_nonneg hP1 hP2) hP3
    exact le_of_mul_le_mul_left hmul hμ0
  · rw [div_le_one hWpos2]
    have hQ1 : 0 ≤ 28 * G * (1 - μ) := mul_nonneg h28G0 (by linarith [hμ1])
    have hQ2 : 0 ≤ 65.1 * β * (1 + dd / 9 - α) :=
      mul_nonneg (mul_nonneg (by norm_num) hβpos.le) (by linarith [hα_hi])
    have hid : 2 * (19.7568 * β + 16 * G + 5.4) - (28 * G * μ + 65.1 * β * α)
        = 28 * G * (1 - μ) + 65.1 * β * (1 + dd / 9 - α)
          + (2 * (19.7568 * β + 16 * G + 5.4) - 28 * G - 65.1 * β * (1 + dd / 9)) := by ring
    rw [← sub_nonneg, hid]; exact add_nonneg (add_nonneg hQ1 hQ2) hGW2

/-- (`main.tex` lines 2161–2164) The reference radius `r_φ` of the length variance lies in
`[.85, 1]`. The bounds on the angular weight `a_* / √s` and `0 < μ ≤ 1` come from (E.INV). -/
theorem stress_rφ_bounds {D : SixHarmonics} (h1 : D.toSixScalars.InitialBounds)
    (hμ0 : 0 < lengthMean D.x) (hμ1 : lengthMean D.x ≤ 1)
    (hα_lo : 1 / lengthMean D.x ≤ lengthWeight D.s D.x / √D.s)
    (hα_hi : lengthWeight D.s D.x / √D.s ≤ 1 + spread D.x / 9) (hd : spread D.x ≤ 0.20)
    {β : ℝ} (hβ : β = 0.28 ∨ β = 0.39) :
    0.85 ≤ (stressCore β D).rφ ∧ (stressCore β D).rφ ≤ 1 := by
  obtain ⟨hG, _, _, _, hLc, hW, _, _, _, _, _⟩ := stressCore_fields β D
  have hmin0 : (0 : ℝ) ≤ min (D.x 6) 0.16 := le_min (h1.x_nonneg 6) (by norm_num)
  have hmin16 : min (D.x 6) 0.16 ≤ 0.16 := min_le_right _ _
  have hβpos : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  have hGlo : 0.36 + β * (0.958632 - 2607 / 280 * (0.08 * 0.16)) ≤ (stressCore β D).G := by
    rw [hG]; nlinarith [mul_nonneg hβpos.le (show (0:ℝ) ≤ 0.16 - min (D.x 6) 0.16 by linarith)]
  have hGhi : (stressCore β D).G ≤ 0.36 + β * 0.958632 := by
    rw [hG]; nlinarith [mul_nonneg hβpos.le hmin0]
  have hαμ : 1 ≤ (lengthWeight D.s D.x / √D.s) * lengthMean D.x := (div_le_iff₀ hμ0).mp hα_lo
  have hrφ_eq : (stressCore β D).rφ
      = (28 * (stressCore β D).G * lengthMean D.x + 65.1 * β * (lengthWeight D.s D.x / √D.s))
          / (2 * (19.7568 * β + 16 * (stressCore β D).G + 5.4)) := by
    simp only [Core.rφ, show (stressCore β D).D = D from rfl]; rw [hLc, hW]; ring
  rw [hrφ_eq]
  exact stress_rφ_aux hβ hGlo hGhi hμ0 hμ1 hαμ hα_hi hd

private theorem stress_variance_sq {W d Tp s β : ℝ} (hβ : β = 0.28 ∨ β = 0.39)
    (hWnn : 0 ≤ W) (hWle : W ≤ 24.848) (hd0 : 0 ≤ d) (hTp : Tp ≤ 0.007168 * d)
    (hs : 0.9557 ≤ s) :
    (W * √(0.017 * d) + 116.25 * β * √(Tp / (7 * s))) ^ 2 ≤ 22.4 * d := by
  have hβ39 : β ≤ 0.39 := by rcases hβ with rfl | rfl <;> norm_num
  have hβ0 : 0 ≤ β := by rcases hβ with rfl | rfl <;> norm_num
  have hs0 : (0 : ℝ) < 7 * s := by linarith [hs]
  have hb1 : √(0.017 * d) ≤ 0.1304 * √d := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 0.017)]
    exact mul_le_mul_of_nonneg_right
      (by rw [show (0.1304:ℝ) = √(0.1304 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
          exact Real.sqrt_le_sqrt (by norm_num)) (Real.sqrt_nonneg d)
  have hdiv : Tp / (7 * s) ≤ 0.03274 ^ 2 * d := by
    rw [div_le_iff₀ hs0]
    nlinarith [hTp, mul_nonneg hd0 (show (0:ℝ) ≤ s - 0.9557 by linarith), hd0]
  have hb2 : √(Tp / (7 * s)) ≤ 0.03274 * √d := by
    calc √(Tp / (7 * s)) ≤ √(0.03274 ^ 2 * d) := Real.sqrt_le_sqrt hdiv
      _ = 0.03274 * √d := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have e1 : W * √(0.017 * d) ≤ 24.848 * (0.1304 * √d) :=
    le_trans (mul_le_mul_of_nonneg_right hWle (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left hb1 (by norm_num))
  have e2 : 116.25 * β * √(Tp / (7 * s)) ≤ 116.25 * 0.39 * (0.03274 * √d) := by
    calc 116.25 * β * √(Tp / (7 * s))
        ≤ 116.25 * 0.39 * √(Tp / (7 * s)) :=
          mul_le_mul_of_nonneg_right (by nlinarith [hβ39]) (Real.sqrt_nonneg _)
      _ ≤ 116.25 * 0.39 * (0.03274 * √d) := mul_le_mul_of_nonneg_left hb2 (by norm_num)
  have hinner_nn : 0 ≤ W * √(0.017 * d) + 116.25 * β * √(Tp / (7 * s)) :=
    add_nonneg (mul_nonneg hWnn (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  have hinner_le : W * √(0.017 * d) + 116.25 * β * √(Tp / (7 * s)) ≤ 4.7247 * √d := by
    nlinarith [e1, e2, Real.sqrt_nonneg d]
  have hsq : (W * √(0.017 * d) + 116.25 * β * √(Tp / (7 * s))) ^ 2 ≤ (4.7247 * √d) ^ 2 :=
    pow_le_pow_left₀ hinner_nn hinner_le 2
  have hrhs : (4.7247 * √d) ^ 2 = 4.7247 ^ 2 * d := by rw [mul_pow, Real.sq_sqrt hd0]
  nlinarith [hsq, hrhs, hd0]

/-- (`main.tex` lines 2150–2165) The length variance of `φ` relative to `r_φ` is covered by
`σ` and `V_c` with `V_φ = .017 d`. The variance is bounded by (E.V). -/
theorem stress_variance {D : SixHarmonics} {β : ℝ} (hx : ∀ i, 0 ≤ D.x i)
    (hsum : ∑ i, D.x i = 7) (hX : ∀ i, D.x i ≤ 2.6) (hd : spread D.x ≤ 0.20) (hs : 0.9557 ≤ D.s)
    (hrφ0 : 0.85 ≤ (stressCore β D).rφ) (hrφ1 : (stressCore β D).rφ ≤ 1)
    (hTp : (stressTest D.x).correction D.x ≤ 0.007168 * spread D.x) (hβ : β = 0.28 ∨ β = 0.39) :
    ∃ Vφ : ℝ, 0 ≤ Vφ ∧ lengthVariance (stressCore β D).D.x (stressCore β D).rφ ≤ Vφ
      ∧ ((stressCore β D).W * √Vφ + 2 * (stressCore β D).P.β * (stressCore β D).T.c
          * (stressCore β D).T.Yc
          * √((stressCore β D).T.correction (stressCore β D).D.x / (7 * (stressCore β D).D.s))) ^ 2
        ≤ 4 * (stressCore β D).P.σ * (stressCore β D).P.Vc := by
  have hspread0 : (0 : ℝ) ≤ spread D.x :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  obtain ⟨hG, _, _, _, _, hW, _, _, _, _, _⟩ := stressCore_fields β D
  have hmin16 : min (D.x 6) 0.16 ≤ 0.16 := min_le_right _ _
  have hβpos : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  have hβ39 : β ≤ 0.39 := by rcases hβ with rfl | rfl <;> norm_num
  have hmin0 : (0 : ℝ) ≤ min (D.x 6) 0.16 := le_min (hx 6) (by norm_num)
  have hGhi : (stressCore β D).G ≤ 0.36 + β * 0.958632 := by
    rw [hG]; nlinarith [mul_nonneg hβpos.le hmin0]
  have hG0 : 0 ≤ (stressCore β D).G := by
    rw [hG]
    nlinarith [mul_nonneg hβpos.le (show (0:ℝ) ≤ 0.16 - min (D.x 6) 0.16 by linarith), hβpos]
  have hWnn : 0 ≤ (stressCore β D).W := by rw [hW]; nlinarith [hG0, hβpos]
  have hWle : (stressCore β D).W ≤ 24.848 := by rw [hW]; nlinarith [hGhi, hβ39]
  have hlv : lengthVariance D.x (stressCore β D).rφ ≤ 0.017 * spread D.x :=
    (lengthVariance_le hx hsum hX (le_trans hd (by norm_num))).2.1 _ hrφ0 hrφ1 hd
  refine ⟨0.017 * spread D.x, mul_nonneg (by norm_num) hspread0, hlv, ?_⟩
  have hc1 : 2 * (stressCore β D).P.β * (stressCore β D).T.c * (stressCore β D).T.Yc
      = 116.25 * β := by simp only [stressCore, stressParams, stressTest, TestCoeffs.Yc]; ring
  have hc4 : 4 * (stressCore β D).P.σ * (stressCore β D).P.Vc = 22.4 * spread D.x := by
    simp only [stressCore, stressParams]; ring
  rw [hc1, hc4]
  exact stress_variance_sq hβ hWnn hWle hspread0 hTp hs

/-- (`main.tex` lines 2056–2066) The cross term between the normalized first harmonic and
the diagonal correction is bounded by `1.25 ⟪V, y⟫² + .685 ‖y‖²`. The two inputs on the correction
`Z = corrMap u e (stressTest x)` are the norm bound `‖Z v‖² ≤ .001024 ‖v‖²` and the inner-product
bound `⟪V v, Z v⟫ ≥ -.01216 ‖v‖²`. -/
theorem stress_cross {k : ℕ}
    (u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1)))
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (x : Fin 7 → ℝ)
    (hN : ∀ v, ‖corrMap u e (stressTest x) v‖ ^ 2 ≤ 0.001024 * ‖v‖ ^ 2)
    (hNV : ∀ v, -(0.0128 * 0.95) * ‖v‖ ^ 2
      ≤ ⟪normalizedHarmonic u v, corrMap u e (stressTest x) v⟫) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, ∀ y : EuclideanSpace ℝ (Fin (k + 1)),
      10.5 * (stressTest x).a * ((stressTest x).r - 1)
          * (⟪normalizedHarmonic u ξ, y⟫ * ⟪corrMap u e (stressTest x) ξ, y⟫
            - ⟪normalizedHarmonic u ξ, corrMap u e (stressTest x) ξ⟫ * ‖y‖ ^ 2)
        ≤ 1.25 * ⟪normalizedHarmonic u ξ, y⟫ ^ 2 + 0.685 * ‖y‖ ^ 2 := by
  intro ξ hξ y
  have hξ2 : ‖ξ‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp hξ]; norm_num
  have hcoeff : 10.5 * (stressTest x).a * ((stressTest x).r - 1) = 35.28 := by
    norm_num [stressTest]
  rw [hcoeff]
  have hb2 : ⟪corrMap u e (stressTest x) ξ, y⟫ ^ 2 ≤ 0.001024 * ‖y‖ ^ 2 := by
    have h1 := real_inner_mul_inner_self_le (corrMap u e (stressTest x) ξ) y
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
    have h2 := hN ξ
    rw [hξ2, mul_one] at h2
    nlinarith [h1, mul_nonneg (show (0:ℝ) ≤ 0.001024 - ‖corrMap u e (stressTest x) ξ‖ ^ 2 by
      linarith [h2]) (sq_nonneg ‖y‖)]
  have hc : -(0.01216 : ℝ) ≤ ⟪normalizedHarmonic u ξ, corrMap u e (stressTest x) ξ⟫ := by
    have h3 := hNV ξ
    rw [hξ2, mul_one] at h3
    linarith [h3]
  nlinarith [sq_nonneg (2.5 * ⟪normalizedHarmonic u ξ, y⟫
      - 35.28 * ⟪corrMap u e (stressTest x) ξ, y⟫), hb2,
    mul_nonneg (sq_nonneg ‖y‖)
      (show (0:ℝ) ≤ ⟪normalizedHarmonic u ξ, corrMap u e (stressTest x) ξ⟫ + 0.01216 by
        linarith [hc]), sq_nonneg ‖y‖]

end HarmonicMap
