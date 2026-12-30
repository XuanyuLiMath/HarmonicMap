module

public import HarmonicMap.Defs.SelfNC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combining the gains from the first two columns

III.7B.3 of `main.tex`. The numerator estimates remain valid
at zero spread and for antiparallel vectors.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two contributions to the signed correction (FR26). -/
theorem self_nc_improve {p q X V Y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 0.70)
    (hy : 0 ≤ X * V + Y) :
    (0.267 + 1.86 * p + 4.53 * p ^ 2) * (X * V + Y) - 2.81 * p * V ^ 2 ≤
      selfNCGain p X V Y / (4 * (30.3 + 6.7 * q)) +
      0.00326 * p ^ 2 * (2 * 196 * 216.7 * (X * V + Y) / (4 * (32 + 4 * q))) := by
  have h₁ : (0.267 + 1.86 * p + 2.545 * p ^ 2) * (X * V + Y) - 2.81 * p * V ^ 2 ≤
      selfNCGain p X V Y / (4 * (30.3 + 6.7 * q)) := by
    rw [le_div_iff₀ (by positivity)]
    have h : (0.267 + 1.86 * p + 2.545 * p ^ 2) * (4 * (30.3 + 6.7 * q)) ≤
        2 * (1.5057 + 7.69 * p) * (12.44 + 23.20 * p) := by
      linarith only [hp, sq_nonneg p, hq', mul_le_mul_of_nonneg_left hq' hp,
        mul_le_mul_of_nonneg_left hq' (sq_nonneg p)]
    unfold selfNCGain
    linarith only [mul_le_mul_of_nonneg_right h hy, mul_nonneg (mul_nonneg hp hq) (sq_nonneg V)]
  have h₂ : 1.985 * (X * V + Y) ≤
      0.00326 * (2 * 196 * 216.7 * (X * V + Y) / (4 * (32 + 4 * q))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [hy, mul_le_mul_of_nonneg_right hq' hy]
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg p)]

/-- A cost comparison with the common factor one quarter on the original vector costs. -/
theorem self_nc_join {p q X V Y y a n : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 0.70)
    (hy : 0 ≤ X * V + Y)
    (h₁ : y / 4 ≤ selfNCY p q X V - selfNCGain p X V Y / (4 * (30.3 + 6.7 * q)))
    (h₂ : a / 4 ≤ selfNCA q X V - 2 * 196 * 216.7 * (X * V + Y) / (4 * (32 + 4 * q)))
    (h₃ : n / 4 ≤ selfNCN q X V) :
    (y + 0.00326 * p ^ 2 * a + 0.000724 * p ^ 2 * n) / 4 ≤
      selfNCY p q X V + 0.00326 * p ^ 2 * selfNCA q X V + 0.000724 * p ^ 2 * selfNCN q X V -
        ((0.267 + 1.86 * p + 4.53 * p ^ 2) * (X * V + Y) - 2.81 * p * V ^ 2) := by
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg p),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg p), self_nc_improve hp hq hq' hy]

end HarmonicMap
