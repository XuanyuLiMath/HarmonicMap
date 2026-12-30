module

public import HarmonicMap.SixSphere.SelfFENumeric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Expansion of the two low degrees

III.5C.1 of `main.tex`. Use the excess of (ER) and the two squares of
(2D.5). The form on the residual has positive slack even before
adding the two squares.
-/

public section

namespace HarmonicMap

private theorem fe_slack {M S T : ℝ} (hm : 0 ≤ M) (hs : 0 ≤ S) (ht : 0 ≤ T) :
    22.83 * S + 6.35 * T - 4.4 * M ≤
      (8 * 6.3536 - 96.55 + 45.53 - 4.2) * M +
      (18 * 6.3536 - 45.53 - 36 - 10) * S + 6.3536 * T := by
  have h : 0 ≤ 0.0088 * M + 0.0048 * S + 0.0036 * T :=
    add_nonneg (add_nonneg (mul_nonneg (by norm_num) hm) (mul_nonneg (by norm_num) hs))
      (mul_nonneg (by norm_num) ht)
  linarith only [h]

private theorem fe_low_terms (m b β y : ℝ) :
    0.65 * m ^ 2 + (45.53 / 7 - 7.1) * b * m +
      (2.40 - 36 / 44) * b ^ 2 - 2 * (1313357 / 27500 * β) * b * y ≤
      6.3536 * (8 * (3 / 16 * b ^ 2) + 18 * (b ^ 2 / 44 - 2 * β * b * y)) +
      (45.53 - 96.55) * (m ^ 2 + 3 / 16 * b ^ 2) -
      45.53 * ((6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2) + b ^ 2 / 44 - 2 * β * b * y) -
      (-90.7 * m ^ 2 + 7.1 * m * b - 3.36 * b ^ 2) -
      36 * (b ^ 2 / 44 - 2 * β * b * y) +
      (3 / 16 * 1.14 * (112 / 11) ^ 2 / 14 * b ^ 2 -
      2 * (1.14 * 18 * (112 / 11) / 14) * β * b * y) := by
  linarith only [sq_nonneg b, sq_nonneg m]

/-- The scalar lower bound (5C.2) with the excess T and the derivative mass L. -/
theorem self_fe_algebra {d m b y z M S T L D E V N R Δ : ℝ} (hd : 0.01 ≤ d)
    (hm : 0 ≤ M) (hs : 0 ≤ S) (ht : 0 ≤ T) (hl : L ≤ D)
    (hn : M = N - (m ^ 2 + 3 / 16 * b ^ 2))
    (hr : Δ = R - (6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2))
    (he : T = E - (8 * N + 18 * R - 8 * m ^ 2 -
      18 * (6 / 7 * m ^ 2 - 1 / 7 * m * b + 5 / 56 * b ^ 2)))
    (hΔ : Δ = S + b ^ 2 / 44 - 2 * (Real.sqrt 3 / 4 * selfZonalC 2 * selfZonalC 3) * b * y)
    (hv :
      (selfZonalT 2 * (Real.sqrt 3 / 4 * b) - selfZonalU 2 * y) ^ 2 / 14 +
      (40 / 11 * y - selfZonalU 2 / 6 * (Real.sqrt 3 / 4 * b) - selfZonalU 4 / 6 * z) ^ 2 ≤ V) :
    let β := Real.sqrt 3 / 4 * selfZonalC 2 * selfZonalC 3
    let γ := selfZonalC 4 * selfZonalC 5
    0.65 * m ^ 2 + (45.53 / 7 - 7.1) * b * m +
      (2.40 - 36 / 44) * b ^ 2 - 2 * (1313357 / 27500 * β) * b * y +
      1.25 * y ^ 2 + 1.14 * (40 / 11 * y - 3 * β * b - 22 / 3 * γ * z) ^ 2 +
      (22.83 * S + 6.35 * T + (d * L - 4.4 * M)) ≤
      6.3536 * E + 1.14 * V - 96.55 * N + 45.53 * (N - R) -
      (-90.7 * m ^ 2 + 7.1 * m * b - 3.36 * b ^ 2) + d * D - 36 * Δ - (4.2 * M + 10 * S) := by
  intro β γ
  have h₁ := self_fe_numeric b y z
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 1.14))
  change 3 / 16 * 1.14 * (112 / 11) ^ 2 / 14 * b ^ 2 -
      2 * (1.14 * 18 * (112 / 11) / 14) * β * b * y + 1.25 * y ^ 2 +
      1.14 * (40 / 11 * y - 3 * β * b - 22 / 3 * γ * z) ^ 2 ≤ 1.14 * V at h₂
  change Δ = S + b ^ 2 / 44 - 2 * β * b * y at hΔ
  have h₃ := fe_low_terms m b β y
  have hd' : 0 ≤ d := le_trans (by norm_num) hd
  linarith only [fe_slack hm hs ht, h₂, h₃, hn, hr, he, hΔ, mul_le_mul_of_nonneg_left hl hd']

end HarmonicMap
