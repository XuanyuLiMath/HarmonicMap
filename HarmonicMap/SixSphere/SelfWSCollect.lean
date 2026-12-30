module

public import HarmonicMap.Defs.SelfWRSix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# Combining the means with the angular estimate

III.4G.4 of `main.tex`. Cancel both mean residuals, the first-mode
correction and both degree-two expressions.
-/

public section

namespace HarmonicMap

/-- The scalar bookkeeping for (4G.2), with the remaining strong rotation explicit. -/
theorem self_ws_collect {b v I O W K K' l a c d g F H R N J V H₂ D E S
    A B C G U Y X P₂ L Rc Lc Pc Jc Z M T Q Jf X' Sh S₂ H₁ D₁ B₁ B₂ Rw
    Xo Ro Wc E' Y' : ℝ}
    (hw : b + 31 * v + I + O + W - K - K' + l * (1.47 - a + c - d - g - 0.13) +
      F + H + R - N - J + V - H₂ ≤
      D + E + S - A + B - C - G + U - Y + X + P₂ + L)
    (hz : E' + H₂ + P₂ ≤ Rc - Lc - Pc + Jc + Z + M + T + (Q - Jf - X') +
      Sh + S₂ + H₁ + D₁ + (B₁ + 0.20 * l) + B₂ + Rw + W)
    (ho : Xo ≤ Jf + Ro + 14 * v + I + O)
    (hp : Pc = Wc + N) (hj : Jc = V) (hx : X = X') (he : E = E')
    (hr : R - Ro = Y') :
    b + 17 * v - K - K' + l * (1.14 - a + c - d - g) + F + H + Y' - J +
      Xo - B₁ - B₂ - Sh - S₂ - H₁ - D₁ ≤
    D + S - A + B - C - G + U - Y + L + Rc - Lc - Wc + Z + M + T + Q + Rw := by
  linarith only [hw, hz, ho, hp, hj, hx, he, hr]

/-- Centering the rotation leaves the angular degrees above the mean. -/
theorem self_ws_center {P M I Y : ℝ} (a : ℝ) (h : P = M * I + Y) :
    2 * a * P - 2 * a * M * I = 2 * a * Y := by
  rw [h]
  ring

/-- The odd mean reserve with either expression for the weak moment budget. -/
theorem self_ws_odd (β μ g p l δ s E : ℝ) :
    let R := (0.15 * β ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let R' := selfWRSixR β (10 * (μ + 0.2 * β))
    let t := fun r => (g + (0.05 + 0.19 * p ^ 2) + 0.08 * (r + 10 * l)) / (1 - δ)
    6 * (t R - s) * E = 6 * (t R' - s) * E := by
  intro R R' t
  have h : R' = R := by
    unfold R' R selfWRSixR
    rw [show 10 * (μ + 0.2 * β) / 10 - 0.2 * β = μ by ring]
  rw [h]

end HarmonicMap
