module

public import HarmonicMap.SixSphere.SelfMultiplierEqual
public import HarmonicMap.SixSphere.SelfMultiplierJump
import HarmonicMap.SixSphere.SelfWJCharges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The low angular pairings of the quadratic multiplier

III.4E.1, `main.tex` lines 15124–15149. Use the diagonal and upward
bounds in (2C.3) for input degrees one to three. The third degree
pays for both its own row and the pairing with the first degree.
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

private theorem wj_low_row {k d u c q x y R : ℝ} (hk : 0 ≤ k)
    (hd : |d| ≤ c * x ^ 2) (hu : |u| ≤ q * x * y)
    (hr : k * c * x ^ 2 + 2 * k * q * x * y ≤ R) :
    0 ≤ k * (d + 2 * u) + R := by
  linarith only [hr, mul_le_mul_of_nonneg_left ((neg_le_abs d).trans hd) hk,
    mul_le_mul_of_nonneg_left ((neg_le_abs u).trans hu) hk]

/-- The six pairings with input degrees one to three fit the five reserved terms. -/
theorem self_wj_low_pairs (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0) (hn : ‖T‖ ^ 2 = 24)
    {k p : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {X : ℕ → 𝓛} (hx : ∀ i, X i ∈ sphericalHarmonic 5 i) :
    let D := fun (φ ψ : 𝓛) =>
      ∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ
    0 ≤ k * (D (X 1) (X 1) + D (X 2) (X 2) + D (X 3) (X 3) +
      2 * D (X 1) (X 3) + 2 * D (X 2) (X 4) + 2 * D (X 3) (X 5)) +
      8.62 * p * ‖X 1‖ ^ 2 + 14 * ‖X 2‖ ^ 2 + 122 * ‖X 3‖ ^ 2 +
      100 * ‖X 4‖ ^ 2 + 160 * ‖X 5‖ ^ 2 := by
  intro D
  have he (i : ℕ) : |D (X i) (X i)| ≤ (i : ℝ) / (i + 3) * Real.sqrt 20 * ‖X i‖ ^ 2 := by
    refine (self_multiplier_equal T hs ht hn i (hx i) (hx i)).trans ?_
    rw [mul_assoc _ ‖X i‖, ← sq]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt ?_) (by positivity)) (sq_nonneg _)
    split_ifs <;> norm_num
  have h₁ : |D (X 1) (X 1)| ≤ (Real.sqrt 20 / 4) * ‖X 1‖ ^ 2 :=
    (he 1).trans_eq (by push_cast; ring)
  have h₂ : |D (X 2) (X 2)| ≤ 0.4 * Real.sqrt 20 * ‖X 2‖ ^ 2 :=
    (he 2).trans_eq (by push_cast; ring)
  have h₃ : |D (X 3) (X 3)| ≤ 0.5 * Real.sqrt 20 * ‖X 3‖ ^ 2 :=
    (he 3).trans_eq (by push_cast; ring)
  have u₁ : |D (X 1) (X 3)| ≤ Real.sqrt 1.35 * ‖X 1‖ * ‖X 3‖ :=
    self_multiplier_one T hs ht hn (hx 1) (hx 3)
  have u₂ : |D (X 2) (X 4)| ≤ Real.sqrt 2.4 * ‖X 2‖ * ‖X 4‖ :=
    (self_multiplier_jump T hn 2 (hx 2) (hx 4)).trans_eq (by norm_num)
  have u₃ : |D (X 3) (X 5)| ≤ Real.sqrt (20 / 7) * ‖X 3‖ * ‖X 5‖ :=
    (self_multiplier_jump T hn 3 (hx 3) (hx 5)).trans_eq (by norm_num)
  have r₁ := wj_low_row hk h₁ u₁ (self_wj_charges hk hk' hp hp' _ _).1
  have r₂ := wj_low_row hk h₂ u₂ (self_wj_charges hk hk' hp hp' _ _).2.1
  have r₃ := wj_low_row hk h₃ u₃ (self_wj_charges hk hk' hp hp' _ _).2.2
  linarith only [r₁, r₂, r₃]

end HarmonicMap
