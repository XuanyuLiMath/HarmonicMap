module

public import HarmonicMap.SixSphere.SelfLPCollect
public import HarmonicMap.SixSphere.SelfEVFifteen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar and weak mean terms of the finite inequality

III.5H.2 and III.6A.2 of `main.tex`. Combine the first four lines of
(FL1) and the (FI25) term with (EV15). The weak penalty keeps its
original signed coordinates from (RE11).
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The scalar comparison with the weak mean cost in the coordinates of (4G.2). -/
theorem self_fl_scalar (M D : Fin 7 → ℝ) (b v : 𝔽) {s ℓ ε l w a : ℝ}
    (hs : 0 < s) (hs' : s ≤ 1) (hw₀ : (1 - s) / s ≤ 0.044)
    (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 0.10) (hl : l = s * ℓ)
    (he : 0 ≤ ε) (he' : ε ≤ 0.01465 + 0.040 * ℓ)
    (hw : 0 ≤ w) (hw' : w ≤ 0.059) (ha : 0 ≤ a)
    (hr' : (0.15 * D (Fin.last 6) ^ 2 + 6.5 * M (Fin.last 6) ^ 2) / 0.03857 ≤ 1)
    (bS q d : ℝ) :
    let μ := M (Fin.last 6)
    let B := D (Fin.last 6)
    let V := μ + 0.2 * B
    let R := (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let W₀ := 10 * V
    let μy := W₀ / 10 - 0.2 * B
    let hy := 0.69 * B - 3.5 * (W₀ / 10)
    let Ky := 0.45 * B + 1.5 * (W₀ / 10)
    let Uv := hy * μy + Ky * B / 14
    let Ub := (21 / 8 * hy * B + Ky * (μy + B)) / 14 - Uv / 5
    let m := Real.sqrt w
    let t := a / (1 - m)
    let a₁ := a * (1 + 0.83 * m)
    let Py := selfREPenalty ℓ w 1.644 8.5 (selfWeakMoment M) (selfWeakMoment D)
    let X := ‖b‖
    let Y := ‖v‖
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let g := 20 * X ^ 2 + 280 * Y ^ 2
    let σ := 12 * X ^ 2 + 160 * Y ^ 2
    let M₀ := 75 * Real.pi / 256
    let H := 396203 / 5600 - 9226893 / 409600 * Real.pi
    let p := 52 * bS / 6.85
    let L := 10 * l
    let Q := 1 + 7.90 * p ^ 2 + 27 * l
    let J := 62.5 * l / 14 * ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ -
      l * (1.7 * X + 56.5 * Y) ^ 2 / 24
    let K := l * R / (693 * 0.84) * (3.1 * X + 255 * Y) ^ 2
    let A := (3.95 + 4.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * bS ^ 2
    let C := (0.34 + 0.544 * Real.sqrt (R * L)) * bS ^ 2
    let S := (4.138 + d) * X ^ 2 + 140.147 * Y ^ 2 - 0.722 * ⟪b, v⟫ - 0.065 * ‖j‖ ^ 2
    let T := l * (1.14 - 9.15 * l + 4.39 * ε - 17 * Y ^ 2 - 0.31 * R) +
      J - K - (0.60 + 0.152 * R ^ 2) * ‖j‖ ^ 2 - q * X ^ 2
    0.00882 - 0.0012 * p ^ 2 + (1.72 + 1.88 * (1 - p) + 0.62 * (1 - p ^ 2)) * bS ^ 2 +
      (1.126 - 9.15 * l - 0.31 * R) * l + (4.138 + d - q) * X ^ 2 +
      (140.147 - 17 * l) * Y ^ 2 - 0.722 * ⟪b, v⟫ - 0.006 * X * Y - K -
      (0.704 + 0.114 * R ^ 2) * ‖j‖ ^ 2 + J + (4.71 - 3 * p - 0.544 * Real.sqrt (R * L)) * bS ^ 2 +
      (-0.50 * R * ‖j‖ ^ 2 + 0.005 * B ^ 2 + 15.43 * V ^ 2 +
        (g * (0.5837 * B ^ 2 - 1.855 * B * V + 1.73 * V ^ 2) - 0.0002 * g * |B * V|) +
        (a₁ - g) * (0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14) +
        t * ℓ * (2.8125 * B ^ 2 + 6.72 * μ ^ 2)) ≤
      -H - 40 * ε ^ 2 / M₀ - 1.30 * Q * (ε / M₀) ^ 2 + A - C + S + T +
        (t * Py - 62.5 * ⟪Ub • b + Uv • v, j⟫ + 0.005 * B ^ 2 + 17 * V ^ 2 -
          σ / (1 + 0.53 * σ) * (Real.sqrt 0.8 * |B| + Real.sqrt 0.83 * |W₀ / 10|) ^ 2) := by
  intro μ B V R W₀ μy hy Ky Uv Ub m t a₁ Py X Y j g σ M₀ H p L Q J K A C S T
  have hr : 0 ≤ R := by unfold R; positivity
  refine add_le_add (self_lp_collect hs hs' hw₀ hℓ hℓ' hl he he' hr hr'
    (norm_nonneg b) (norm_nonneg v) bS ‖j‖ ⟪b, v⟫ ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ q d) ?_
  have hW : W₀ / 10 = V := by unfold W₀; ring
  have hμ : μy = μ := by unfold μy; rw [hW]; exact add_sub_cancel_right μ _
  unfold Ub Uv hy Ky
  rw [hμ, hW]
  exact self_ev_fifteen M D b v ℓ hw hw' ha

end HarmonicMap
