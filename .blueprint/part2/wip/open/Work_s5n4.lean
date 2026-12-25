module

public import P2.StressScalar
public import HarmonicMap.SixSphere.LengthMoments

open scoped Real

@[expose] public section

namespace HarmonicMap

private theorem stress_variance_sq {W d Tp s β : ℝ} (hβ : β = 0.28 ∨ β = 0.39)
    (hWnn : 0 ≤ W) (hWle : W ≤ 24.848) (hd0 : 0 ≤ d) (hTp : Tp ≤ 0.007168 * d)
    (hs : 0.9557 ≤ s) :
    (W * √(0.017 * d) + 116.25 * β * √(Tp / (7 * s))) ^ 2 ≤ 22.4 * d := by
  have hβ39 : β ≤ 0.39 := by rcases hβ with rfl | rfl <;> norm_num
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

/-- **N4** (`main.tex` lines 2270–2288): the length variance of `φ` relative to `r_φ` is covered by
`σ` and `V_c` with `V_φ = .017 d`. Uses II.C.2 (E.V) for the variance and II.5.F3 for `T_p`. -/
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
  have hGhi : (stressCore β D).G ≤ 0.36 + β * 0.958632 := by
    rw [hG]; nlinarith [mul_nonneg hβpos.le (le_min (hx 6) (by norm_num))]
  have hG0 : 0 ≤ (stressCore β D).G := by
    rw [hG]; nlinarith [mul_nonneg hβpos.le (show (0:ℝ) ≤ 0.16 - min (D.x 6) 0.16 by linarith), hβpos]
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

end HarmonicMap
