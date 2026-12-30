module

public import HarmonicMap.Defs.SelfFinal
public import HarmonicMap.SixSphere.SelfFinalCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collection of the scalar terms

III.8.4 of `main.tex`: the terms of (FS1) are collected in the four products `X²`, `V²`,
`(X V - Y) / 2` and `(X V + Y) / 2`, which are nonnegative. This is (8.11).
-/

public section

namespace HarmonicMap

/-- The right side of (8.11) is at most the sum of the terms in (FS1). The letters `K`, `I`, `J`,
`P`, `Q` are the coefficients before the comparison, `η` is the price of the positive part of `Y`,
and `O` is the sum of the inverse costs. -/
theorem self_final_collect {p g R L c d c₁ c₂ τ q f N X V Y K I J P Q η O : ℝ}
    (hY : |Y| ≤ X * V) (hη : 0 ≤ η) (hK : selfPK p g R L c d c₁ c₂ τ q ≤ K)
    (hI : selfPI p g R L q f N ≤ I) (hJ : selfPJ p g R L ≤ J)
    (hm : P + Q ≤ selfPMinus p g R L) (hp : P - Q + η ≤ selfPPlus p g R L)
    (hO : O ≤ selfPCost p g R L τ X V Y) :
    selfPForm p g R L c d c₁ c₂ τ q f N X V Y ≤
      (K + I * X ^ 2 + J * V ^ 2 - P * (X * V) + Q * Y - η * max Y 0) - O := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hY
  have ha : 0 ≤ X * V - Y := by linarith only [h₂]
  have hb : 0 ≤ X * V + Y := by linarith only [h₁]
  have hM : max Y 0 ≤ (X * V + Y) / 2 := max_le (by linarith only [ha]) (by linarith only [hb])
  unfold selfPForm
  linarith only [hK, hO, mul_le_mul_of_nonneg_right hI (sq_nonneg X),
    mul_le_mul_of_nonneg_right hJ (sq_nonneg V), mul_le_mul_of_nonneg_right hm ha,
    mul_le_mul_of_nonneg_right hp hb, mul_le_mul_of_nonneg_left hM hη]

/-- The expansion of the fixed terms, the directional costs and (FL1) into these products. Here
`l = L / 10`, `s` is the squared spread, `E / D` and `F / D` come from the completed square, and
`X₀`, `V₀`, `G`, `H` are the four directional coefficients. -/
theorem self_final_expand (p g R L X V Y h u s w e κ X₀ V₀ G H f χ q A C E F D r m t ℓ θ c k c₁ c₂ :
    ℝ) :
    let l := L / 10
    let j := 0.5476 * X ^ 2 - 6.29 * Y + 18.0625 * V ^ 2
    ((0.225 - 2.996 * p - 2.065 * p ^ 2 + q * (0.285 + 0.070 * p + 0.28 * p ^ 2)) * X ^ 2 +
          (-1.12 + 3.976 * p - 132.45 * h) * Y -
          (0.56 + 2.72 * p + 5.75 * p ^ 2) * X * V + (1.48 - 12.4 * p - 6.2 * p ^ 2) * V ^ 2 +
          ((0.267 + 1.86 * p + 4.53 * p ^ 2) * (X * V + Y) - 2.81 * p * V ^ 2) -
        0.017067 * C * (0.2275 * X ^ 2 - 0.4 * Y + V ^ 2) - (E * X + F * V) ^ 2 / D -
        u * (0.000413 + s)) -
      (0.012 * p ^ 2 * g * X ^ 2 + 2.7 * g * V ^ 2 +
        w * (X₀ * X ^ 2 + V₀ * V ^ 2 + (G + H) * Y + (G - H) * X * V) +
        w * s * (25.5 * e + 26.6 * (κ * X ^ 2 + 39.3 * max Y 0 + 28.3 * V ^ 2))) +
      (0.00882 - 0.0012 * p ^ 2 + (1.72 + 1.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * s +
        (1.126 - 9.15 * l - 0.31 * R) * l + (4.138 + f - 0.30 * χ) * X ^ 2 +
        (140.147 - 17 * l) * V ^ 2 - 0.722 * Y - 0.006 * X * V -
        l * R / (693 * 0.84) * (3.1 * X + 255 * V) ^ 2 - (0.704 + 0.114 * R ^ 2) * j +
        (62.5 * l / 14 * (0.444 * X ^ 2 - 1.07 * Y - 8.5 * V ^ 2) -
          l * (1.7 * X + 56.5 * V) ^ 2 / 24) + (4.71 - 3 * p - 0.544 * r) * s +
        R * (-0.50 * j + c₁ * g + c₂ * (A * (1 + 0.83 * m) - g) + 0.039 * t * ℓ) +
        A * (1.31 * X ^ 2 - 0.28 * V ^ 2 - θ * Y + l * (2.8125 * X ^ 2)) - A * (c + l * k) +
        l * (0.15 + 0.57 * l) - 0.0165 * t * l) =
      (0.00882 - 0.0012 * p ^ 2 - 0.000413 * u +
          s * ((1.72 + 1.88 * (1 - p) + 0.62 * (1 - p ^ 2)) + (4.71 - 3 * p - 0.544 * r) - u -
            25.5 * w * e) +
          (1.276 - 8.58 * (L / 10) - 0.31 * R) * (L / 10) - A * (c + L / 10 * k) -
          0.0165 * t * (L / 10) + R * (c₁ * g + c₂ * (A * (1 + 0.83 * m) - g) + 0.039 * t * ℓ)) +
        ((0.225 - 2.996 * p - 2.065 * p ^ 2 + q * (0.285 + 0.070 * p + 0.28 * p ^ 2)) -
          0.017067 * C * 0.2275 - E ^ 2 / D - 0.012 * p ^ 2 * g - (w * X₀ + 26.6 * w * s * κ) +
          (4.138 + f - 0.30 * χ) - L / 10 * R / (693 * 0.84) * 3.1 ^ 2 -
          (0.704 + 0.114 * R ^ 2 + 0.50 * R) * 0.5476 + 62.5 * (L / 10) / 14 * 0.444 -
          L / 10 * 1.7 ^ 2 / 24 + A * (1.31 + 2.8125 * (L / 10))) * X ^ 2 +
        ((1.48 - 12.4 * p - 6.2 * p ^ 2) - 2.81 * p - 0.017067 * C - F ^ 2 / D - 2.7 * g -
          w * V₀ - w * s * (26.6 * 28.3) + (140.147 - 17 * (L / 10)) -
          L / 10 * R / (693 * 0.84) * 255 ^ 2 - (0.704 + 0.114 * R ^ 2 + 0.50 * R) * 18.0625 -
          62.5 * (L / 10) / 14 * 8.5 - L / 10 * 56.5 ^ 2 / 24 - A * 0.28) * V ^ 2 -
        ((0.56 + 2.72 * p + 5.75 * p ^ 2) - (0.267 + 1.86 * p + 4.53 * p ^ 2) +
          2 * (E * F) / D + w * (G - H) + 0.006 +
          2 * (3.1 * 255) * (L / 10 * R / (693 * 0.84)) + 2 * (1.7 * 56.5) * (L / 10) / 24) *
          (X * V) +
        ((-1.12 + 3.976 * p - 132.45 * h) + (0.267 + 1.86 * p + 4.53 * p ^ 2) +
          0.4 * (0.017067 * C) - w * (G + H) - 0.722 +
          6.29 * (0.704 + 0.114 * R ^ 2 + 0.50 * R) - 1.07 * (62.5 * (L / 10) / 14) - θ * A) * Y -
        w * s * (26.6 * 39.3) * max Y 0 := by
  intro l j
  simp only [self_final_denominator, l, j]
  ring

end HarmonicMap
