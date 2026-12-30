module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Angular projection costs for the two uses of (JW0)

III.1.12, `main.tex` lines 7369–7405. The same costs hold with the larger
inverse estimate `C = .08353` by using tighter upper bounds on `D_F`.
-/

public section

namespace HarmonicMap

/-- Evaluation of (RC) with α = 0.50 and κ = 6.5. -/
theorem self_j_one_reserve {s Z R v : ℝ} (hZ : 0 ≤ Z) (hZ' : Z ≤ 0.56)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let β : ℝ := 0.345
    let γ : ℝ := 0
    let a : ℝ := 0.58
    let b := 1 - a
    let c : ℝ := 1.6
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * b ^ 2) - h₀
    let T := 70 * a - 15.75 * b + 37.5 * c
    let K₁ := 3.5 * a + 15.75 * b
    let G := 0.36 + 3 * γ / 11 + β * T₀
    let L₀ := β * a ^ 2
    let J := 18 * β * h₀
    let Lc := 62.5 * β * a * c
    let DH := 26.25 * L₀ + J
    let Dm := (110 * L₀ + 5 * J) / 7
    let Af := fun Df D' : ℝ => β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L₀ - D'
    let DF := fun Df D' : ℝ => 26.25 * L₀ + D' - β * K₁ ^ 2 / Df +
      (β * T * K₁ / Df + D') ^ 2 / Af Df D'
    let D₀ := fun C κ : ℝ => G / C - Lc ^ 2 * v / (32 * κ)
    let RC := fun C κ Df D' : ℝ => R * (max (DH - D₀ C κ) 0 / (18 * s) * (1 - v) +
      0.015 * max (DF Df D' - max (D₀ C κ) DH) 0 * Z * v * (1 - v))
    0 < Af 63 (0.50 * Dm) ∧ DH ≤ DF 63 (0.50 * Dm) ∧ 0 ≤ D₀ 0.08353 6.5 ∧
      RC 0.08353 6.5 63 (0.50 * Dm) ≤ R * 0.0015 := by
  intro β γ a b c h₀ T₀ T K₁ G L₀ J Lc DH Dm Af DF D₀ RC
  have h₀' : 5.567 ≤ D₀ 0.08353 6.5 := by
    dsimp only [D₀, G, T₀, Lc, b, a, c, h₀, β, γ]
    norm_num
    linarith only [hv']
  have hD : DH ≤ D₀ 0.08353 6.5 := by
    refine le_trans ?_ h₀'
    norm_num [DH, L₀, J, a, h₀, β]
  have hf : DF 63 (0.50 * Dm) ≤ 6.279 := by
    norm_num [DF, Af, Dm, L₀, J, T, K₁, b, a, c, h₀, β]
  refine ⟨?_, ?_, le_trans ?_ hD, ?_⟩
  · norm_num [Af, Dm, L₀, J, T, b, a, c, h₀, β]
  · norm_num [DF, Af, Dm, DH, L₀, J, T, K₁, b, a, c, h₀, β]
  · norm_num [DH, L₀, J, a, h₀, β]
  · unfold RC
    rw [max_eq_right (sub_nonpos.mpr hD), zero_div, zero_mul, zero_add, max_eq_left hD]
    apply mul_le_mul_of_nonneg_left _ hR
    have hp : max (DF 63 (0.50 * Dm) - D₀ 0.08353 6.5) 0 ≤ 0.712 :=
      max_le (by linarith only [hf, h₀']) (by positivity)
    have h : 0.015 * max (DF 63 (0.50 * Dm) - D₀ 0.08353 6.5) 0 * Z ≤
        0.015 * (0.712) * 0.56 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hZ' hZ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hv (sub_nonneg.mpr hv')),
      sq_nonneg (v - 0.5)]

/-- Evaluation of (RC) with α = 0.60 and κ = 11.25. -/
theorem self_j_two_reserve {s Z R v : ℝ} (hZ : 0 ≤ Z) (hZ' : Z ≤ 0.56)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let β : ℝ := 0.51
    let γ : ℝ := 0
    let a : ℝ := 0.59
    let b := 1 - a
    let c : ℝ := 1.6
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * b ^ 2) - h₀
    let T := 70 * a - 15.75 * b + 37.5 * c
    let K₁ := 3.5 * a + 15.75 * b
    let G := 0.36 + 3 * γ / 11 + β * T₀
    let L₀ := β * a ^ 2
    let J := 18 * β * h₀
    let Lc := 62.5 * β * a * c
    let DH := 26.25 * L₀ + J
    let Dm := (110 * L₀ + 5 * J) / 7
    let Af := fun Df D' : ℝ => β * (T ^ 2 / Df - 31.25 * c ^ 2) - 35 * L₀ - D'
    let DF := fun Df D' : ℝ => 26.25 * L₀ + D' - β * K₁ ^ 2 / Df +
      (β * T * K₁ / Df + D') ^ 2 / Af Df D'
    let D₀ := fun C κ : ℝ => G / C - Lc ^ 2 * v / (32 * κ)
    let RC := fun C κ Df D' : ℝ => R * (max (DH - D₀ C κ) 0 / (18 * s) * (1 - v) +
      0.015 * max (DF Df D' - max (D₀ C κ) DH) 0 * Z * v * (1 - v))
    0 < Af 63 (0.60 * Dm) ∧ DH ≤ DF 63 (0.60 * Dm) ∧ 0 ≤ D₀ 0.08353 11.25 ∧
      RC 0.08353 11.25 63 (0.60 * Dm) ≤ R * 0.0051 := by
  intro β γ a b c h₀ T₀ T K₁ G L₀ J Lc DH Dm Af DF D₀ RC
  have h₀' : 8.962 - 2.52 * v ≤ D₀ 0.08353 11.25 := by
    dsimp only [D₀, G, T₀, Lc, b, a, c, h₀, β, γ]
    norm_num
    linarith only [hv]
  have hD : DH ≤ D₀ 0.08353 11.25 := by
    refine le_trans ?_ h₀'
    norm_num [DH, L₀, J, a, h₀, β]
    linarith only [hv']
  have hf : DF 63 (0.60 * Dm) ≤ 9.882 := by
    norm_num [DF, Af, Dm, L₀, J, T, K₁, b, a, c, h₀, β]
  refine ⟨?_, ?_, le_trans ?_ hD, ?_⟩
  · norm_num [Af, Dm, L₀, J, T, b, a, c, h₀, β]
  · norm_num [DF, Af, Dm, DH, L₀, J, T, K₁, b, a, c, h₀, β]
  · norm_num [DH, L₀, J, a, h₀, β]
  · unfold RC
    rw [max_eq_right (sub_nonpos.mpr hD), zero_div, zero_mul, zero_add, max_eq_left hD]
    apply mul_le_mul_of_nonneg_left _ hR
    have hp : max (DF 63 (0.60 * Dm) - D₀ 0.08353 11.25) 0 ≤ 0.92 + 2.52 * v :=
      max_le (by linarith only [hf, h₀']) (by positivity)
    have h : 0.015 * max (DF 63 (0.60 * Dm) - D₀ 0.08353 11.25) 0 * Z ≤
        0.015 * (0.92 + 2.52 * v) * 0.56 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hZ' hZ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hv (sub_nonneg.mpr hv')),
      sq_nonneg (v - 0.5), mul_nonneg (sq_nonneg (v - 2 / 3)) (show 0 ≤ v + 1 / 3 by positivity)]

end HarmonicMap
