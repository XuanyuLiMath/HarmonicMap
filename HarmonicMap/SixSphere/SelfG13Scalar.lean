module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar contradiction for (G13)

III.1.21, `main.tex` lines 9371–9424. After extracting the linear
contribution of the residual variance, clear the denominators in
the last-axis expression and expand at the lower endpoint.
-/

public section

namespace HarmonicMap

private theorem g_thirteen_spread {d : ℝ} (hd : 0 ≤ d) :
    0.167 * d - 0.0072 ≤ (0.042 + 0.308 * (21 * d / (9 + 23 * d))) * d := by
  have hp : 0 < 9 + 23 * d := by positivity
  field_simp
  linarith only [sq_nonneg (d - 0.134), hd]

private theorem g_thirteen_last {ℓ : ℝ} (hl : 0.10 ≤ ℓ) (hl' : ℓ ≤ 0.16) :
    let y := (7 - ℓ) / 6
    let n := 0.03 * (1 / y + 1 / ℓ)
    let b := (1 - ℓ) ^ 2 / 6
    0.0185 ≤ 0.167 * b - 2.669 * (0.0063 * b / (ℓ * y)) +
      b * (4 * y * ℓ / (y + ℓ) ^ 2) * (0.090 + 0.419 * n + 1.72 * n ^ 2) := by
  intro y n b
  have hl₀ : 0 < ℓ := by linarith only [hl]
  have hy : 0 < y := by unfold y; linarith only [hl']
  have hp : 0 < ℓ * y * (y + ℓ) ^ 2 := by positivity
  have he :
      (0.167 * b - 2.669 * (0.0063 * b / (ℓ * y)) +
        b * (4 * y * ℓ / (y + ℓ) ^ 2) * (0.090 + 0.419 * n + 1.72 * n ^ 2)) *
        (ℓ * y * (y + ℓ) ^ 2) =
      b * ((0.167 * ℓ * y - 0.0106227) * (y + ℓ) ^ 2 +
        0.36 * (ℓ * y) ^ 2 + 0.05028 * (ℓ * y) * (y + ℓ)) := by
    unfold n
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hp
  rw [he]
  have hl₁ := sub_nonneg.mpr hl
  have hb (k : ℕ) : 0 ≤ (ℓ - 0.10) ^ k * (0.16 - ℓ) :=
    mul_nonneg (pow_nonneg hl₁ k) (sub_nonneg.mpr hl')
  unfold b y
  linarith only [hl₁, hb 1, hb 2, hb 3, hb 4, hb 5, pow_nonneg hl₁ 4]

private theorem g_thirteen_max {z : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44) :
    z * (1.83667 - 1.7 / (1 - 0.2407 * z)) < 0.0112 := by
  have hp : 0 < 1 - 0.2407 * z := by linarith only [hz']
  rw [mul_sub, ← mul_div_assoc, sub_lt_comm, lt_div_iff₀ hp]
  linarith only [hz, sq_nonneg (z - 0.158)]

/-- The last-axis range from .10 to .16 is incompatible with (J8). -/
theorem self_g_thirteen_scalar {z d v ℓ T : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44)
    (hl : 0.10 ≤ ℓ) (hl' : ℓ ≤ 0.16) (hv : v = d - (1 - ℓ) ^ 2 / 6)
    (hv0 : 0 ≤ v) (_hv' : v ≤ 0.059)
    (hT : T ≤ 0.0063 * ((1 - ℓ) ^ 2 / 6) / (ℓ * ((7 - ℓ) / 6)) + 0.0088 * v)
    (hj : let y := (7 - ℓ) / 6
          let n := 0.03 * (1 / y + 1 / ℓ)
          (0.042 + 0.308 * (21 * d / (9 + 23 * d))) * d - 2.669 * T +
            ((1 - ℓ) ^ 2 / 6) * (4 * y * ℓ / (y + ℓ) ^ 2) *
              (0.090 + 0.419 * n + 1.72 * n ^ 2) ≤
            z * (1.8142 + 0.0091 * 0.44 + 0.0379 * d + 1.803 * T -
              1.7 / (1 - 0.2407 * z))) : False := by
  let b := (1 - ℓ) ^ 2 / 6
  let y := (7 - ℓ) / 6
  let n := 0.03 * (1 / y + 1 / ℓ)
  let P := b * (4 * y * ℓ / (y + ℓ) ^ 2) * (0.090 + 0.419 * n + 1.72 * n ^ 2)
  let F := (0.042 + 0.308 * (21 * d / (9 + 23 * d))) * d
  let C := 1.8142 + 0.0091 * 0.44 + 0.0379 * d + 1.803 * T
  change F - 2.669 * T + P ≤ z * (C - 1.7 / (1 - 0.2407 * z)) at hj
  change T ≤ 0.0063 * b / (ℓ * y) + 0.0088 * v at hT
  change v = d - b at hv
  have hb : b ≤ 0.135 := by
    unfold b
    linarith only [hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl')]
  have hy : 0.115 ≤ ℓ * y := by
    unfold y
    linarith only [hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hl')]
  have hcost : 0.0063 * b / (ℓ * y) ≤ 0.0074 := by
    rw [div_le_iff₀ (by linarith only [hy])]
    linarith only [hb, hy]
  have hC : C ≤ 1.83667 + 0.054 * v := by
    unfold C
    linarith only [hb, hv, hT, hcost, hv0]
  have hupper : z * (C - 1.7 / (1 - 0.2407 * z)) < 0.0112 + 0.024 * v := by
    linarith only [g_thirteen_max hz hz', mul_le_mul_of_nonneg_left hC hz.le,
      mul_le_mul_of_nonneg_right hz' hv0, hv0]
  have hd : 0 ≤ d := by linarith only [hv, hv0, show 0 ≤ b by unfold b; positivity]
  have hF : 0.167 * d - 0.0072 ≤ F := g_thirteen_spread hd
  have hP : 0.0185 ≤ 0.167 * b - 2.669 * (0.0063 * b / (ℓ * y)) + P :=
    g_thirteen_last hl hl'
  linarith only [hF, hP, hT, hv, hv0, hj, hupper]

end HarmonicMap
