module

public import HarmonicMap.Defs.SelfLG
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Combining the two directions in (EV2)

III.6B.1 and III.6C.1 of `main.tex`. After dividing by the row weight m,
the coefficient of the derivative is a multiple of the common
coefficient in (6B.1).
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ


private theorem lg_add (A B d m α t w v : ℝ) (hd : d ^ 2 / m = α * (25 / 9) / 20) :
    let R := 25 / 9 * ((13 + 6 * t ^ 2) ^ 2 / 20 + 256 / 280)
    let X := A * w ^ 2 + t ^ 2 * (d * selfLFD 1 0 t) ^ 2 * v ^ 2
    let Y := B * w ^ 2 + t ^ 2 * (d * selfLFD 0 1 t) ^ 2 * v ^ 2
    (X + Y / 14) / m = (A + B / 14) / m * w ^ 2 + α * (t ^ 2 * R * v ^ 2) := by
  dsimp only [selfLFD]
  linear_combination (t ^ 2 * ((13 + 6 * t ^ 2) ^ 2 + 256 / 14) * v ^ 2) * hd

/-- The two unscaled columns, with the correction for (6B.1) on the left. -/
theorem self_lg_point (i j k d m α : ℝ) (P : ℝ → ℝ)
    (hd : d ^ 2 / m = α * (25 / 9) / 20)
    (hp : ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
      selfLGPrice i j k d m r + α * selfLGL (1 - r ^ 2) ≤ P (1 - r ^ 2))
    (t w v : ℝ) (ht : 0 ≤ 1 - t ^ 2) :
    let r := Real.sqrt (1 - t ^ 2)
    let R := 25 / 9 * ((13 + 6 * t ^ 2) ^ 2 / 20 + 256 / 280)
    let X := fun B V => selfLGPotential i j k d B V r * w ^ 2 +
      t ^ 2 * (d * selfLFD B V t) ^ 2 * v ^ 2
    (X 1 0 + X 0 1 / 14) / m + α * (selfLGL (t ^ 2) * w ^ 2) ≤
      P (t ^ 2) * w ^ 2 + α * (t ^ 2 * R * v ^ 2) := by
  intro r R X
  have hr : r ≤ 1 := by
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [sq_nonneg t]⟩
  have h := hp (Real.sqrt_nonneg _) hr
  rw [show 1 - r ^ 2 = t ^ 2 by unfold r; rw [Real.sq_sqrt ht, sub_sub_cancel]] at h
  have he : (X 1 0 + X 0 1 / 14) / m = selfLGPrice i j k d m r * w ^ 2 +
      α * (t ^ 2 * R * v ^ 2) :=
    lg_add (selfLGPotential i j k d 1 0 r) (selfLGPotential i j k d 0 1 r) d m α t w v hd
  rw [he, add_right_comm, ← mul_assoc α (selfLGL _), ← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h (sq_nonneg w)) le_rfl

end HarmonicMap
