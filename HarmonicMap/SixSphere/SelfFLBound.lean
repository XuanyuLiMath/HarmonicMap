module

public import HarmonicMap.Defs.SelfFL
public import HarmonicMap.SixSphere.SelfFLScalar
public import HarmonicMap.SixSphere.SelfFLParameters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The full scalar estimate

III.6A.2 of `main.tex`. Use the fixed multipliers from (FI18).
Keep both mean penalties and the separate scalar correction
of (RE11) when applying (EV15).
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem fl_bound_collect {A K t C Ps Py Z F U B V Y : ℝ}
    (h : A ≤ K + (t * Py - U + B + V - Y)) :
    A + t * (-C + Ps) + F - Z ≤
      K + (B + V - U - Y) + F + t * (-C + Ps + Py) - Z := by
  linarith only [h]

/-- (FL1) with all three scalar additions and the weak mean bound (EV15). -/
theorem self_fl_bound (M D : Fin 7 → ℝ) (b v : 𝔽) {s ℓ ε l w : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hw₀ : (1 - s) / s ≤ 0.044)
    (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 0.10) (hl : l = s * ℓ)
    (he : 0 ≤ ε) (he' : ε ≤ 0.01465 + 0.040 * ℓ)
    (hw : 0 ≤ w) (hw' : w ≤ 0.059)
    (hr' : (0.15 * D (Fin.last 6) ^ 2 + 6.5 * M (Fin.last 6) ^ 2) / 0.03857 ≤ 1)
    (bS m₀ C Ps : ℝ) :
    let μ := M (Fin.last 6)
    let B := D (Fin.last 6)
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
    let d := 0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.15 * δ₁
    let χ := 62.5 ^ 2 * ‖j‖ ^ 2 / (4 * 107.8 * (1 - 1.63 * l - R))
    let J := 62.5 * l / 14 * ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ -
      l * (1.7 * X + 56.5 * Y) ^ 2 / 24
    let K := l * R / (693 * 0.84) * (3.1 * X + 255 * Y) ^ 2
    let W₀ := 10 * V
    let μy := W₀ / 10 - 0.2 * B
    let hy := 0.69 * B - 3.5 * (W₀ / 10)
    let Ky := 0.45 * B + 1.5 * (W₀ / 10)
    let Uv := hy * μy + Ky * B / 14
    let Ub := (21 / 8 * hy * B + Ky * (μy + B)) / 14 - Uv / 5
    let Py := selfREPenalty ℓ w 1.644 8.5 (selfWeakMoment M) (selfWeakMoment D)
    let σ := 12 * X ^ 2 + 160 * Y ^ 2
    let M₀ := 75 * Real.pi / 256
    let H := 396203 / 5600 - 9226893 / 409600 * Real.pi
    let Q := 1 + 7.90 * p ^ 2 + 27 * l
    let A := (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * bS ^ 2
    let C₀ := (0.34 + 0.544 * Real.sqrt (R * L)) * bS ^ 2
    let S := (4.138 + selfFEValue d) * X ^ 2 + 140.147 * Y ^ 2 - 0.722 * ⟪b, v⟫ - 0.065 * ‖j‖ ^ 2
    let T := l * (1.14 - 9.15 * l + 4.39 * ε - 17 * Y ^ 2 - 0.31 * R) +
      J - K - (0.60 + 0.152 * R ^ 2) * ‖j‖ ^ 2 - 0.30 * χ * X ^ 2
    let U := 62.5 * ⟪Ub • b + Uv • v, j⟫
    let Z := σ / (1 + 0.53 * σ) * (Real.sqrt 0.8 * |B| + Real.sqrt 0.83 * |W₀ / 10|) ^ 2
    selfFLValue b v bS B μ m₀ l ℓ w C Ps ≤
      -H - 40 * ε ^ 2 / M₀ - 1.30 * Q * (ε / M₀) ^ 2 + A - C₀ + S + T +
        (0.005 * B ^ 2 + 17 * V ^ 2 - U - Z) + l * (0.15 + 0.57 * l + 16.5 * m₀ ^ 2) +
        t * (-C + Ps + Py) - 0.0165 * t * l := by
  intro μ B X Y j p L V R g m δ₁ a t d χ J K W₀ μy hy Ky Uv Ub Py σ M₀ H Q A C₀ S T U Z
  have hl' : 0 ≤ l := hl.symm ▸ mul_nonneg hs.le hℓ
  have ha : 0 ≤ a := by unfold a g δ₁ R L; positivity
  exact fl_bound_collect (self_fl_scalar M D b v hs hs' hw₀ hℓ hℓ' hl he he' hw hw' ha
    hr' bS (0.30 * χ) (selfFEValue d))

end HarmonicMap
