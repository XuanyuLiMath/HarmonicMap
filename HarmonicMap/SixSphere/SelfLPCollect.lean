module

public import HarmonicMap.SixSphere.SelfLPBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Scalar terms of the strong comparison

III.5H.2 of `main.tex`. Add the scalar part of (SC3)
to the terms in (4G.2), (AK2) and (FI25). The mixed
weak moments and round terms enter unchanged.
-/

public section

namespace HarmonicMap

/-- First four lines of (FL1) with its separate (FI25) term. -/
theorem self_lp_collect {s ℓ ε l R X V : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hw : (1 - s) / s ≤ 0.044) (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 0.10) (hl : l = s * ℓ)
    (he : 0 ≤ ε) (he' : ε ≤ 0.01465 + 0.040 * ℓ)
    (hr : 0 ≤ R) (hr' : R ≤ 1) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (b j m z q d : ℝ) :
    let M := 75 * Real.pi / 256
    let H := 396203 / 5600 - 9226893 / 409600 * Real.pi
    let p := 52 * b / 6.85
    let L := 10 * l
    let Q := 1 + 7.90 * p ^ 2 + 27 * l
    let J := 62.5 * l / 14 * z - l * (1.7 * X + 56.5 * V) ^ 2 / 24
    let K := l * R / (693 * 0.84) * (3.1 * X + 255 * V) ^ 2
    let A := (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * b ^ 2
    let C := (0.34 + 0.544 * Real.sqrt (R * L)) * b ^ 2
    let S := (4.138 + d) * X ^ 2 + 140.147 * V ^ 2 - 0.722 * m - 0.065 * j ^ 2
    let Y := l * (1.14 - 9.15 * l + 4.39 * ε - 17 * V ^ 2 - 0.31 * R) +
      J - K - (0.60 + 0.152 * R ^ 2) * j ^ 2 - q * X ^ 2
    0.00882 - 0.0012 * p ^ 2 + (1.72 + 1.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * b ^ 2 +
      (1.126 - 9.15 * l - 0.31 * R) * l + (4.138 + d - q) * X ^ 2 +
      (140.147 - 17 * l) * V ^ 2 - 0.722 * m - 0.006 * X * V - K -
      (0.704 + 0.114 * R ^ 2) * j ^ 2 + J + (4.71 - 3 * p - 0.544 * Real.sqrt (R * L)) * b ^ 2 ≤
        -H - 40 * ε ^ 2 / M - 1.30 * Q * (ε / M) ^ 2 + A - C + S + Y := by
  intro M H p L Q J K A C S Y
  have hp : 0.00882 - 0.0012 * p ^ 2 - 0.18 * b ^ 2 - 0.014 * l ≤
      -H - 40 * ε ^ 2 / M - 1.30 * Q * (ε / M) ^ 2 + 4.39 * ε * l :=
    self_lp_bound hs hs' hw hℓ hℓ' hl he he' b
  have hj : (0.665 + 0.152 * R ^ 2) * j ^ 2 ≤ (0.704 + 0.114 * R ^ 2) * j ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [pow_le_pow_left₀ hr hr' 2]
  unfold A C S Y
  linarith only [hp, hj, mul_nonneg hx hv]

end HarmonicMap
