module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Projection payment after (G3)

III.1.9, `main.tex` lines 6769–6775. With the smaller angular inverse
constant, the first positive part vanishes and the second is controlled
directly using Z₀ ≤ .807.
-/

public section

namespace HarmonicMap

/-- Evaluation of (RC) with α = .55 and κ = 4.5. -/
theorem self_sixth_reserve {s Z R v : ℝ} (hZ : 0 ≤ Z) (hZ' : Z ≤ 0.807)
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    let β : ℝ := 0.30
    let γ : ℝ := 0.02
    let a : ℝ := 0.56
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
    0 < Af 68 (0.55 * Dm) ∧ DH ≤ DF 68 (0.55 * Dm) ∧ 0 ≤ D₀ 0.095 4.5 ∧
      RC 0.095 4.5 68 (0.55 * Dm) ≤ R * 0.0075 := by
  intro β γ a b c h₀ T₀ T K₁ G L₀ J Lc DH Dm Af DF D₀ RC
  have hD : DH ≤ D₀ 0.095 4.5 := by
    dsimp only [D₀, DH, L₀, J, G, T₀, Lc, b, a, c, h₀, β, γ]
    linarith only [hv']
  have hf : DF 68 (0.55 * Dm) - DH ≤ 2.47 := by
    norm_num [DF, Af, Dm, DH, L₀, J, T, K₁, b, a, c, h₀, β]
  refine ⟨?_, ?_, le_trans ?_ hD, ?_⟩
  · norm_num [Af, Dm, L₀, J, T, b, a, c, h₀, β]
  · norm_num [DF, Af, Dm, DH, L₀, J, T, K₁, b, a, c, h₀, β]
  · norm_num [DH, L₀, J, a, h₀, β]
  · have hp : max (DF 68 (0.55 * Dm) - max (D₀ 0.095 4.5) DH) 0 ≤ 2.47 :=
      max_le ((sub_le_sub_left (le_max_right _ _) _).trans hf) (by norm_num)
    unfold RC
    rw [max_eq_right (sub_nonpos.mpr hD), zero_div, zero_mul, zero_add]
    apply mul_le_mul_of_nonneg_left _ hR
    have h : 0.015 * max (DF 68 (0.55 * Dm) - max (D₀ 0.095 4.5) DH) 0 * Z ≤ 0.03 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hZ' hZ
        (by norm_num)).trans (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg hv (sub_nonneg.mpr hv')),
      sq_nonneg (v - 0.5)]

end HarmonicMap
