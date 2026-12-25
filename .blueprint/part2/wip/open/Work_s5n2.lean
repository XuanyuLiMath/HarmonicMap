module

public import P2.StressScalar

@[expose] public section

namespace HarmonicMap

private theorem stress_paid_aux {G v β : ℝ} (hβ : β = 0.28 ∨ β = 0.39)
    (hGlo : 0.36 + β * (0.958632 - 2607 / 280 * (0.08 * 0.16)) ≤ G) (hv1 : v ≤ 1) :
    12.225024 * β ≤ G / 0.082 - (65.1 * β) ^ 2 * v / (32 * (36 * β)) - β * 1.25
    ∧ 16.3 * β ≤ G / 0.082 - (65.1 * β) ^ 2 * v / (32 * (36 * β)) - β * 1.25
    ∧ 0 ≤ G / 0.082 - (65.1 * β) ^ 2 * v / (32 * (36 * β)) := by
  rcases hβ with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0) (by norm_num : (32 * (36 * 0.28) : ℝ) ≠ 0),
        le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.28)))]
      nlinarith [hGlo, hv1]
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0) (by norm_num : (32 * (36 * 0.28) : ℝ) ≠ 0),
        le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.28)))]
      nlinarith [hGlo, hv1]
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0) (by norm_num : (32 * (36 * 0.28) : ℝ) ≠ 0),
        le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.28)))]
      nlinarith [hGlo, hv1]
  · refine ⟨?_, ?_, ?_⟩
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0) (by norm_num : (32 * (36 * 0.39) : ℝ) ≠ 0),
        le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.39)))]
      nlinarith [hGlo, hv1]
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0) (by norm_num : (32 * (36 * 0.39) : ℝ) ≠ 0),
        le_sub_iff_add_le, le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.39)))]
      nlinarith [hGlo, hv1]
    · rw [div_sub_div _ _ (by norm_num : (0.082 : ℝ) ≠ 0) (by norm_num : (32 * (36 * 0.39) : ℝ) ≠ 0),
        le_div_iff₀ (by norm_num : (0:ℝ) < 0.082 * (32 * (36 * 0.39)))]
      nlinarith [hGlo, hv1]

/-- **N2** (`main.tex` lines 2270–2288): for the eight-column test the projection cost `𝒟` vanishes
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

end HarmonicMap
