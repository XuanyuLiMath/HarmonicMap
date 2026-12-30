module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positivity of the final moment bound

III.3E.7, `main.tex` (M.13). The coefficients depend affinely on the weak
mass. At each endpoint we pay for the mixed term with a different square.
-/

public section

namespace HarmonicMap

private theorem moment_thirteen_endpoint {X V Z A B C : ℝ}
    (hn : 12 * X ^ 2 + 168 * V ^ 2 = 1) (q : ℝ) (hq : 0 ≤ q) (hc : 0 ≤ C)
    (hx : 0.1 ≤ 2 * q * (12 * Z + A) - C)
    (hv : 1.4 ≤ 2 * q * (168 * Z + B) - q ^ 2 * C) :
    0 < Z + A * X ^ 2 + B * V ^ 2 - C * X * V := by
  refine pos_of_mul_pos_right ?_ (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hq)
  have hz := congrArg (fun t => 2 * q * Z * t) hn
  linarith only [hn, hz, mul_le_mul_of_nonneg_right hx (sq_nonneg X),
    mul_le_mul_of_nonneg_right hv (sq_nonneg V), mul_nonneg hc (sq_nonneg (X - q * V))]

/-- The lower bound in (M.13) is positive throughout the weak mass interval. -/
theorem self_moment_thirteen {m l X V : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l) (hl' : l ≤ 0.10)
    (hn : 12 * X ^ 2 + 168 * V ^ 2 = 1) :
    let H := -0.1291 - 0.0781 * l + (2.33 - 11.43 * 0.232 ^ 2 - 1.01 * l) * m ^ 2
    let A := 1.896 - 0.894 * m + 1.025 * m ^ 2 + 2.7188 * l
    let B := 29.82 - 20.8 * m + 32.5 * m ^ 2 + 6.72 * l
    let C := 0.27 + 2.70 * m + 19.27 * m ^ 2 + 2.688 * l
    0 < H - (0.008 + 0.112 * m + m ^ 2) + A * X ^ 2 + B * V ^ 2 - C * X * V := by
  let Z (t : ℝ) := -0.1291 - 0.0781 * t + (2.33 - 11.43 * 0.232 ^ 2 - 1.01 * t) * m ^ 2 -
    (0.008 + 0.112 * m + m ^ 2)
  let A (t : ℝ) := 1.896 - 0.894 * m + 1.025 * m ^ 2 + 2.7188 * t
  let B (t : ℝ) := 29.82 - 20.8 * m + 32.5 * m ^ 2 + 6.72 * t
  let C (t : ℝ) := 0.27 + 2.70 * m + 19.27 * m ^ 2 + 2.688 * t
  let F (t : ℝ) := Z t + A t * X ^ 2 + B t * V ^ 2 - C t * X * V
  have h₀ : 0 < F 0 := by
    refine moment_thirteen_endpoint hn 5 (by norm_num) ?_ ?_ ?_
    · dsimp only [C]
      linarith only [hm, sq_nonneg m]
    · dsimp only [Z, A, C]
      linarith only [sq_nonneg (153.5100032 * m - 25.08)]
    · dsimp only [Z, B, C]
      linarith only [sq_nonneg (2088.2000448 * m - 463.66)]
  have h₁ : 0 < F 0.10 := by
    refine moment_thirteen_endpoint hn 3.4 (by norm_num) ?_ ?_ ?_
    · dsimp only [C]
      linarith only [hm, sq_nonneg m]
    · dsimp only [Z, A, C]
      linarith only [sq_nonneg (75.570802176 * m - 17.9184)]
    · dsimp only [Z, B, C]
      linarith only [sq_nonneg (1398.868830464 * m - 300.6008)]
  change 0 < F l
  rcases hl.eq_or_lt with h | h
  · exact h ▸ h₀
  have he : F l = (1 - 10 * l) * F 0 + 10 * l * F 0.10 := by
    dsimp only [F, Z, A, B, C]
    ring
  rw [he]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith only [hl']) h₀.le)
    (mul_pos (mul_pos (by norm_num) h) h₁)

end HarmonicMap
