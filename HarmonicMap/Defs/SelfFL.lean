module

public import HarmonicMap.Defs.SelfFE
public import HarmonicMap.Defs.SelfSphere

/-!
# The scalar terms after the radial comparison

III.6A.2 of `main.tex`. Here bS is the norm of the symmetric mean,
B and μ are signed weak moments, M is the norm of the full mean,
and w denotes the normalized squared spread. The strong mean form Ps
and the correction C enter with the multiplier t.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- (FL1) with (FI25), (FL4), (FI27) and the lower bound (EV15). -/
noncomputable def selfFLValue (b v : 𝔽) (bS B μ M l ℓ w C Ps : ℝ) : ℝ :=
  let X := ‖b‖
  let Y := ‖v‖
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let p := 52 * bS / 6.85
  let L := 10 * l
  let V := μ + 0.2 * B
  let R := (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857
  let g := 20 * X ^ 2 + 280 * Y ^ 2
  let m := Real.sqrt w
  let δ₁ := 0.08 * (R + L)
  let a := g + (0.05 + 0.19 * p ^ 2) + δ₁
  let t := a / (1 - m)
  let d := selfFEValue (0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.15 * δ₁)
  let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R))
  let J := 62.5 * l / 14 * ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ -
    l * (1.7 * X + 56.5 * Y) ^ 2 / 24
  let K := l * R / (693 * 0.84) * (3.1 * X + 255 * Y) ^ 2
  let a₁ := a * (1 + 0.83 * m)
  let W := -0.50 * R * ‖j‖ ^ 2 + 0.005 * B ^ 2 + 15.43 * V ^ 2 +
    (g * (0.5837 * B ^ 2 - 1.855 * B * V + 1.73 * V ^ 2) - 0.0002 * g * |B * V|) +
    (a₁ - g) * (0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14) +
    t * ℓ * (2.8125 * B ^ 2 + 6.72 * μ ^ 2)
  0.00882 - 0.0012 * p ^ 2 + (1.72 + 1.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * bS ^ 2 +
    (1.126 - 9.15 * l - 0.31 * R) * l + (4.138 + d - 0.30 * χ) * X ^ 2 +
    (140.147 - 17 * l) * Y ^ 2 - 0.722 * ⟪b, v⟫ - 0.006 * X * Y - K -
    (0.704 + 0.114 * R ^ 2) * ‖j‖ ^ 2 + J + (4.71 - 3 * p - 0.544 * Real.sqrt (R * L)) * bS ^ 2 +
    W + t * (-C + Ps) + l * (0.15 + 0.57 * l + 16.5 * M ^ 2) - 0.0165 * t * l

end HarmonicMap
