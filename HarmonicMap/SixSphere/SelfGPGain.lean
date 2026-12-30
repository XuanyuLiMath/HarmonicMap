module

public import HarmonicMap.SixSphere.SelfGPLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Tangent and gain from the signed fourth projection

III.4A.6, `main.tex` lines 14081–14100. Use the same tangent for
all values of the last squared singular value, including zero.
-/

public section

namespace HarmonicMap

private theorem gp_tangent {K : ℝ} (hK : 273.35 ≤ K) (Y : ℝ) :
    290 * Y - 0.2236 ≤ K / (32 / 11011) * Y ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg Y),
    sq_nonneg (273.35 * Y - 145 * (32 / 11011))]

/-- Combine the tangent with both pieces of the signed cost and the mean term. -/
theorem self_gp_gain {ε l K Q S T : ℝ} (he : 0 ≤ ε) (hl : 0 ≤ l) (hK : 273.35 ≤ K)
    (hQ : Q ≤ 0.0576) (hS : 0.00363 ≤ S) (hT : T ≤ 0.00234) (W : ℝ) :
    let M := 75 * Real.pi / 256
    let u₀ : ℝ := 27.25 + 5 * 2.25 * 0.68 * 0.10 / (4 + 0.10)
    let L := 9.8865 * (ε / M) + l * (u₀ + 3 / 11 * 1.625)
    let D : ℝ := 143.375
    let A := (M - ε) * 3 / 880
    let C := (Q * L ^ 2 - 2 * l * D * S * L + l ^ 2 * D ^ 2 * T) / 14.7
    l * (0.686 + 4.39 * ε - 4.35 * l) - 0.42 * ε ^ 2 / M ≤
      K * l / (32 / 11011) * (A - W) ^ 2 - C + 2 * l * 145 * W +
        2 * l * ε * (u₀ / 8 + 3 * 1.625 / 80) := by
  intro M u₀ L D A C
  obtain ⟨hb, ht⟩ := self_gp_loss he hl
  have hL : 0 ≤ L := le_trans (by positivity) hb
  have h₁ := mul_le_mul_of_nonneg_left (gp_tangent hK (A - W)) hl
  have h₂ := mul_le_mul_of_nonneg_right hQ (sq_nonneg L)
  have h₃ := mul_le_mul_of_nonneg_right hS (mul_nonneg hl hL)
  have h₄ := mul_le_mul_of_nonneg_right hT (sq_nonneg l)
  have h₅ := mul_le_mul_of_nonneg_left hb hl
  have h₆ := mul_le_mul_of_nonneg_left self_radial_reference_bounds.1.le hl
  have h₇ : 6.98 * l * ε ≤ 2 * l * ε * (u₀ / 8 + 3 * 1.625 / 80) := by
    unfold u₀
    linarith only [mul_nonneg hl he]
  change 0.0576 * L ^ 2 / 14.7 ≤ 0.42 * ε ^ 2 / M + 2.35 * l * ε + 3.05 * l ^ 2 at ht
  change l * (10.74 * ε + 27.879 * l) ≤ l * L at h₅
  change l * 0.92038 ≤ l * M at h₆
  unfold C D
  unfold A at h₁ ⊢
  have hd (x : ℝ) : x / 14.7 = x * 10 / 147 := by ring
  rw [hd] at ht ⊢
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, ht, hl, mul_nonneg hl he, sq_nonneg l]

end HarmonicMap
