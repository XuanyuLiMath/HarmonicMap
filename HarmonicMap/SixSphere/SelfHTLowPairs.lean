module

public import HarmonicMap.SixSphere.SelfMultiplierEqual
public import HarmonicMap.SixSphere.SelfMultiplierJump
import HarmonicMap.SixSphere.SelfXOPrices
import HarmonicMap.SixSphere.SelfHTSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic multiplier on angular degrees two and three

III.5B.1 of `main.tex`. Retain the improved diagonal estimates and
pay for each upward pairing from the corresponding high degree.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ht_low_row {k d u c q x y a b : ℝ} (hk : 0 ≤ k)
    (hd : |d| ≤ c * x ^ 2) (hu : |u| ≤ Real.sqrt q * x * y)
    (hb : 0 < b) (hq : 0 ≤ q) (h : k ^ 2 * q ≤ b * (a - k * c)) :
    0 ≤ k * (d + 2 * u) + a * x ^ 2 + b * y ^ 2 := by
  have hs : (2 * k * Real.sqrt q) ^ 2 ≤ 4 * b * ((a - k * c) * 1) := by
    rw [mul_pow, Real.sq_sqrt hq]
    linarith only [h]
  linarith only [self_xo_complete hb hs y x,
    mul_le_mul_of_nonneg_left ((neg_le_abs d).trans hd) hk,
    mul_le_mul_of_nonneg_left ((neg_le_abs u).trans hu) hk]

/-- Costs of the two remaining rows of the quadratic multiplier. -/
theorem self_ht_low_pairs (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (hn : ‖T‖ ^ 2 = 24)
    {k p : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {X : ℕ → 𝓛} (hx : ∀ i, X i ∈ sphericalHarmonic 5 i) :
    let D := fun (φ ψ : 𝓛) =>
      ∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ
    0 ≤ k * (D (X 2) (X 2) + D (X 3) (X 3) +
      2 * D (X 2) (X 4) + 2 * D (X 3) (X 5)) +
      11.5 * p * ‖X 2‖ ^ 2 + 12.75 * p * ‖X 3‖ ^ 2 +
      100 * ‖X 4‖ ^ 2 + 160 * ‖X 5‖ ^ 2 := by
  intro D
  have h₂ : |D (X 2) (X 2)| ≤ 0.4 * Real.sqrt 12.8 * ‖X 2‖ ^ 2 := by
    refine (self_multiplier_equal T hs ht hn 2 (hx 2) (hx 2)).trans_eq ?_
    norm_num
    ring
  have h₃ : |D (X 3) (X 3)| ≤ 0.5 * Real.sqrt 11 * ‖X 3‖ ^ 2 := by
    refine (self_multiplier_equal T hs ht hn 3 (hx 3) (hx 3)).trans_eq ?_
    norm_num
    ring
  have u₂ : |D (X 2) (X 4)| ≤ Real.sqrt 2.4 * ‖X 2‖ * ‖X 4‖ :=
    (self_multiplier_jump T hn 2 (hx 2) (hx 4)).trans_eq (by norm_num)
  have u₃ : |D (X 3) (X 5)| ≤ Real.sqrt (20 / 7) * ‖X 3‖ * ‖X 5‖ :=
    (self_multiplier_jump T hn 3 (hx 3) (hx 5)).trans_eq (by norm_num)
  have hk₂ : k ^ 2 ≤ 50.61 * p := by
    linarith only [pow_le_pow_left₀ hk hk' 2, mul_le_of_le_one_right hp hp', hp]
  have r₂ : 0 ≤ k * (D (X 2) (X 2) + 2 * D (X 2) (X 4)) +
      11.5 * p * ‖X 2‖ ^ 2 + 100 * ‖X 4‖ ^ 2 := by
    refine ht_low_row hk h₂ u₂ (by norm_num) (by norm_num) ?_
    linarith only [hk₂, mul_le_mul_of_nonneg_right self_ht_rates.1.le hp,
      mul_le_mul_of_nonneg_right hk' (Real.sqrt_nonneg 12.8)]
  have r₃ : 0 ≤ k * (D (X 3) (X 3) + 2 * D (X 3) (X 5)) +
      12.75 * p * ‖X 3‖ ^ 2 + 160 * ‖X 5‖ ^ 2 := by
    refine ht_low_row hk h₃ u₃ (by norm_num) (by norm_num) ?_
    linarith only [hk₂, mul_le_mul_of_nonneg_right self_ht_rates.2.1.le hp,
      mul_le_mul_of_nonneg_right hk' (Real.sqrt_nonneg 11)]
  linarith only [r₂, r₃]

end HarmonicMap
