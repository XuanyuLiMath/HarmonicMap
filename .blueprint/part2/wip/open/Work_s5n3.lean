module

public import P2.StressScalar
public import HarmonicMap.Defs.SixSphereMoments

@[expose] public section

namespace HarmonicMap

open scoped Real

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

/-- **N3** (`main.tex` lines 2270–2288): the reference radius `r_φ` of the length variance lies in
`[.85, 1]`. The bounds on the angular weight `a_* / √s` and `0 < μ ≤ 1` come from II.B.5 (E.INV) and
II.C.1. -/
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

end HarmonicMap
