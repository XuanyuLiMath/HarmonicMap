module

public import HarmonicMap.Defs.SelfFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The coefficients of the quadratic part

III.8.4 of `main.tex`: comparison of the coefficients behind (FS1), before rounding, with `I`, `J`,
`D_-` and `D_+` in (8.10). Here `C = 28 g + 1 + 3.60 p² + 2.4 (R + L)`, and `A` stands for `a` in
(8.3).
-/

public section

namespace HarmonicMap

/-- The numerical denominator in (FL1), as a rational factor. -/
theorem self_final_denominator (x : ℝ) : x / (693 * 0.84) = x * (25 / 14553) := by
  rw [show (693 * 0.84 : ℝ) = 14553 / 25 by norm_num, div_div_eq_mul_div, mul_div_assoc]

/-- The three bounds for the completed square with denominator `1.2 + 2 p²`. -/
theorem self_final_square {p : ℝ} (hp : 0 ≤ p) :
    (0.54 * p + 0.025) ^ 2 / (1.2 + 2 * p ^ 2) ≤ 0.117 * p + 0.0006 ∧
      (0.16 * p + 0.13) ^ 2 / (1.2 + 2 * p ^ 2) ≤ 0.027 ∧
      2 * ((0.54 * p + 0.025) * (0.16 * p + 0.13)) / (1.2 + 2 * p ^ 2) ≤ 0.145 * p + 0.0055 := by
  have hD : 0 < 1.2 + 2 * p ^ 2 := by positivity
  refine ⟨(div_le_iff₀ hD).mpr ?_, (div_le_iff₀ hD).mpr ?_, (div_le_iff₀ hD).mpr ?_⟩
  · nlinarith only [mul_nonneg hp (sq_nonneg (p - 0.62)), hp, sq_nonneg p]
  · nlinarith only [sq_nonneg (p - 0.73)]
  · nlinarith only [mul_nonneg hp (sq_nonneg (p - 0.30)), hp, sq_nonneg p]

/-- The first coefficient `χ` is at most `.954 - .228 p² - .057 L`. -/
theorem self_final_chi {p R L r χ : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hd : 0 < 1 - 0.163 * L - R) (hr : r + R ≤ 0.954 - 0.228 * p ^ 2 - 0.241 * L)
    (hχ : χ ≤ r / (1 - 0.163 * L - R)) : χ ≤ 0.954 - 0.228 * p ^ 2 - 0.057 * L := by
  refine hχ.trans ((div_le_iff₀ hd).mpr ?_)
  have hb : 0 ≤ (0.046 + 0.228 * p ^ 2 + 0.057 * L) * (0.163 * L + R) := by positivity
  linarith only [hb, hr, hL]

/-- The coefficient of `X²`. -/
theorem self_final_i {p g R L q f χ W N E : ℝ} (hg : 0 ≤ g) (hp : p ^ 2 ≤ 1)
    (hR : 0 ≤ R) (hR' : R ≤ 0.954) (hL : 0 ≤ L)
    (hχ : χ ≤ 0.954 - 0.228 * p ^ 2 - 0.057 * L) (hW : W ≤ N) (hE : E ≤ 0.117 * p + 0.0006) :
    let A := selfPA p g R L
    let C := 28 * g + 1 + 3.60 * p ^ 2 + 2.4 * (R + L)
    selfPI p g R L q f N ≤
      (0.225 - 2.996 * p - 2.065 * p ^ 2 + q * (0.285 + 0.070 * p + 0.28 * p ^ 2)) -
        0.017067 * C * 0.2275 - E - 0.012 * p ^ 2 * g - W + (4.138 + f - 0.30 * χ) -
        L / 10 * R / (693 * 0.84) * 3.1 ^ 2 - (0.704 + 0.114 * R ^ 2 + 0.50 * R) * 0.5476 +
        62.5 * (L / 10) / 14 * 0.444 - L / 10 * 1.7 ^ 2 / 24 + A * (1.31 + 2.8125 * (L / 10)) := by
  intro A C
  have hA : 0 ≤ A := by unfold A selfPA; positivity
  have h₁ := mul_nonneg hA hL
  have h₂ := mul_le_mul_of_nonneg_right hp hg
  have h₃ := mul_le_mul_of_nonneg_left hR' hR
  have h₄ := mul_le_mul_of_nonneg_left hR' hL
  have h₅ := mul_nonneg hL hR
  unfold selfPI
  change _ + (0.296 + 0.281 * A) * L + f + _ - N ≤ _
  have hA' : A = g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L) := rfl
  unfold C
  simp only [self_final_denominator]
  linarith only [h₁, h₂, h₃, h₄, h₅, hA', hχ, hW, hE, hg, hR, hL, sq_nonneg p]

/-- The coefficient of `V²`. -/
theorem self_final_j {p g R L w V₀ F : ℝ} (hg : 0 ≤ g) (hR : 0 ≤ R)
    (hR' : R ≤ 0.954) (hL : 0 ≤ L) (hw : w ≤ 0.025) (hV : w * V₀ ≤ 6.63 + 0.74 * p)
    (hF : F ≤ 0.027) :
    let A := selfPA p g R L
    let C := 28 * g + 1 + 3.60 * p ^ 2 + 2.4 * (R + L)
    selfPJ p g R L ≤
      (1.48 - 12.4 * p - 6.2 * p ^ 2) - 2.81 * p - 0.017067 * C - F - 2.7 * g - w * V₀ -
        w * ((6.85 / 52) ^ 2 * p ^ 2) * (26.6 * 28.3) + (140.147 - 17 * (L / 10)) -
        L / 10 * R / (693 * 0.84) * 255 ^ 2 - (0.704 + 0.114 * R ^ 2 + 0.50 * R) * 18.0625 -
        62.5 * (L / 10) / 14 * 8.5 - L / 10 * 56.5 ^ 2 / 24 - A * 0.28 := by
  intro A C
  have h₃ := mul_le_mul_of_nonneg_left hR' hR
  have h₅ := mul_nonneg hL hR
  have h₆ := mul_le_mul_of_nonneg_right hw (sq_nonneg p)
  unfold selfPJ A C selfPA
  simp only [self_final_denominator]
  linarith only [h₃, h₅, h₆, hV, hF, hg, hR, hL, sq_nonneg p]

/-- The coefficient of `(X V - Y) / 2`. -/
theorem self_final_dminus {p g R L h θ w F G E : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g) (hR : 0 ≤ R)
    (hR' : R ≤ 0.954) (hL : 0 ≤ L) (hh : 0 ≤ h) (hθ : 2.04 ≤ θ)
    (hG : -(2 * (w * G)) ≤ 1.93 - 1.43 * p) (hE : E ≤ 0.145 * p + 0.0055) :
    let A := selfPA p g R L
    let C := 28 * g + 1 + 3.60 * p ^ 2 + 2.4 * (R + L)
    ((0.56 + 2.72 * p + 5.75 * p ^ 2) - (0.267 + 1.86 * p + 4.53 * p ^ 2) + E + w * (F - G) +
        0.006 + 2 * (3.1 * 255) * (L / 10 * R / (693 * 0.84)) + 2 * (1.7 * 56.5) * (L / 10) / 24) +
      ((-1.12 + 3.976 * p - 132.45 * h) + (0.267 + 1.86 * p + 4.53 * p ^ 2) +
        0.4 * (0.017067 * C) - w * (F + G) - 0.722 + 6.29 * (0.704 + 0.114 * R ^ 2 + 0.50 * R) -
        1.07 * (62.5 * (L / 10) / 14) - θ * A) ≤ selfPMinus p g R L := by
  intro A C
  have hA : 0 ≤ A := by unfold A selfPA; positivity
  have h₁ := mul_le_mul_of_nonneg_right hθ hA
  have h₃ := mul_le_mul_of_nonneg_left hR' hR
  have h₅ := mul_nonneg hL hR
  have hA' : A = g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L) := rfl
  unfold selfPMinus C
  simp only [self_final_denominator]
  linarith only [hp, h₁, h₃, h₅, hA', hG, hE, hg, hR, hL, hh, sq_nonneg p]

/-- The coefficient of `(X V + Y) / 2`. -/
theorem self_final_dplus {p g R L h θ w F G E : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g) (hR : 0 ≤ R)
    (hL : 0 ≤ L) (hh : h ≤ 0.0203) (hθ : θ ≤ 3.60) (hw : w ≤ 0.025)
    (hF : 2 * (w * F) ≤ 0.98 + 5.74 * p) (hE : E ≤ 0.145 * p + 0.0055) :
    let A := selfPA p g R L
    let C := 28 * g + 1 + 3.60 * p ^ 2 + 2.4 * (R + L)
    ((0.56 + 2.72 * p + 5.75 * p ^ 2) - (0.267 + 1.86 * p + 4.53 * p ^ 2) + E + w * (F - G) +
        0.006 + 2 * (3.1 * 255) * (L / 10 * R / (693 * 0.84)) + 2 * (1.7 * 56.5) * (L / 10) / 24) -
      ((-1.12 + 3.976 * p - 132.45 * h) + (0.267 + 1.86 * p + 4.53 * p ^ 2) +
        0.4 * (0.017067 * C) - w * (F + G) - 0.722 + 6.29 * (0.704 + 0.114 * R ^ 2 + 0.50 * R) -
        1.07 * (62.5 * (L / 10) / 14) - θ * A) +
      w * ((6.85 / 52) ^ 2 * p ^ 2) * (26.6 * 39.3) ≤ selfPPlus p g R L := by
  intro A C
  have hA : 0 ≤ A := by unfold A selfPA; positivity
  have h₁ := mul_le_mul_of_nonneg_right hθ hA
  have h₅ := mul_nonneg hL hR
  have h₆ := mul_le_mul_of_nonneg_right hw (sq_nonneg p)
  have hA' : A = g + (0.05 + 0.19 * p ^ 2) + 0.08 * (R + L) := rfl
  unfold selfPPlus C
  simp only [self_final_denominator]
  linarith only [hp, h₁, h₅, h₆, hA', hF, hE, hg, hR, hL, hh, sq_nonneg p, sq_nonneg R]

end HarmonicMap
