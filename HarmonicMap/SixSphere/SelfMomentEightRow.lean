module

public import HarmonicMap.SixSphere.SelfMomentEightExpand
public import HarmonicMap.SixSphere.SelfMomentEightSpread
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A single strong coordinate in the leading lower bound

III.3E.4, `main.tex` lines 13341–13371. Combine the directional
part of the cubic shift with the first harmonic before bounding
the error by its absolute value.
-/

public section

namespace HarmonicMap

/-- The coordinate estimate giving (M.8) before Cauchy–Schwarz. -/
theorem self_moment_eight_row (b v M B m k ρ o ℓ : ℝ) (hm : 0 ≤ m)
    (hρ : 1.052 < ρ) (hρ' : ρ < 1.074) (ho : 0.0965 < o) (ho' : o < 0.107)
    (hk : 0.430 < k) (hk' : k < 0.455) (hM : |M| ≤ 1.30 * m)
    (hB : |B - k * M| ≤ 0.80 * m ^ 2) :
    let μ := v - 0.2 * b
    let t := 0.6 * b + 8 * v
    let d := -0.5 * b
    let c := 7 * Real.sqrt (32 / 2079) / 16
    (1.896 - 0.894 * m - 0.275 * m ^ 2 + 2.45 * ℓ) * b ^ 2 +
        (29.82 - 20.8 * m) * v ^ 2 - (0.27 + 2.70 * m + 6.27 * m ^ 2) * |b * v| +
        (32.5 * m ^ 2 + 6.72 * ℓ) * μ ^ 2 ≤
      (1.208 - 0.64 * m + 2.45 * ℓ) * b ^ 2 +
        (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * μ ^ 2 - 23 / 14 * (μ * b) +
        (ρ * t * (22 * μ / 7 + 4 * b / 7) - 2 * t * M * μ + d * (ρ + M) * μ +
          c * (o * (42 * t - 9 * d) - B * (18 * t + 9 * d)) * b) := by
  intro μ t d c
  obtain ⟨ha, hd, he⟩ := self_moment_eight_rates hρ hρ' ho ho'
  have he' := mul_le_mul_of_nonneg_right he.le (abs_nonneg (b * v))
  rw [← abs_mul] at he'
  have h₁ := (abs_le.mp he').1
  have h₂ := (abs_le.mp (self_moment_eight_spread b v M B m k hm hk hk' hM hB)).1
  have heq := self_moment_eight_expand b v ρ o c M B m ℓ
  dsimp only [μ, t, d, c] at heq ⊢
  linarith only [heq, h₁, h₂, mul_le_mul_of_nonneg_right ha.le (sq_nonneg b),
    mul_le_mul_of_nonneg_right hd.le (sq_nonneg v), mul_nonneg hm (sq_nonneg b),
    mul_nonneg (sq_nonneg m) (sq_nonneg b), mul_nonneg hm (abs_nonneg (b * v)),
    mul_nonneg (sq_nonneg m) (abs_nonneg (b * v))]

end HarmonicMap
