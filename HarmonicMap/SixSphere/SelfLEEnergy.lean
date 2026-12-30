module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The common energy estimate for the linear sources

III.6B.1 of `main.tex`, (6B.1). The pointwise comparison leaves a
nonnegative cubic remainder. The integrated comparison uses the
weighted gap from (AX6) and the radial square with coefficient three.
-/

public section

namespace HarmonicMap

/-- The pointwise comparison of the multiplier with the radial weight. -/
theorem self_le_d (x : ℝ) (hi : 0 ≤ x) (hl : x ≤ 1) :
    let D := 25 / 9 * ((13 + 6 * x) ^ 2 / 20 + 256 / 280)
    let D₁ := (25 / 9 : ℝ) * (19 ^ 2 / 20 + 256 / 280)
    let χ := D₁ / 6.3536
    χ < 8.30 ∧ x * D + (D₁ + 1.14 * χ) * (1 - x) + 26.66 * x * (1 - x) ≤
      χ * (6.3536 + 1.14 * (1 - x)) := by
  intro D D₁ χ
  constructor
  · norm_num [χ, D₁]
  · have h : 0 ≤ x * (1 - x) * (1 / 150 + 5 * x) :=
      mul_nonneg (mul_nonneg hi (sub_nonneg.mpr hl)) (by positivity)
    unfold D χ D₁
    linarith only [h]

/-- Integrating the pointwise comparison and spending the gap gives (6B.1). -/
theorem self_le_energy {A D S X E L M N : ℝ} (hm : 0 ≤ M) (hn : 0 ≤ N)
    (he : 0 ≤ E) (hE : E = D - 50.2 * M - 13.5 * N)
    (hg : 11.856 * N ≤ S) (hx : 0 ≤ 26.66 * X + L) :
    let D₁ := (25 / 9 : ℝ) * (19 ^ 2 / 20 + 256 / 280)
    let χ := D₁ / 6.3536
    A + (D₁ + 1.14 * χ) * S + 26.66 * X ≤ χ * D →
      A ≤ 8.30 * E + 417 * M - 624 * N + L := by
  intro D₁ χ ha
  norm_num [χ, D₁] at ha
  linarith only [hm, hn, he, hE, hg, hx, ha]

end HarmonicMap
