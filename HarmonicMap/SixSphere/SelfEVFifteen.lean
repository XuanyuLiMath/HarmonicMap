module

public import HarmonicMap.SixSphere.SelfEVWeak
public import HarmonicMap.SixSphere.SelfEVLoss
public import HarmonicMap.SixSphere.SelfEVFourteen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A lower bound for the weak mean contribution

III.6A.2 of `main.tex`. Apply (EV14) with signed weak moments.
The estimate includes the cost of (WH8) using the
strong moments of the same frame.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem ev_collect {a g R j Q P V B U A D H E : ℝ}
    (hi : U ≤ 0.50 * R * j ^ 2 + g * P)
    (hh : H ≤ 0.48 * g * B ^ 2 + 1.57 * V ^ 2)
    (hm : a * Q + E ≤ D)
    (hq : A ≤ g * Q - g * P - 0.48 * g * B ^ 2) :
    -0.50 * R * j ^ 2 + 0.005 * B ^ 2 + 15.43 * V ^ 2 + A +
      (a - g) * Q + E ≤ D - U + 0.005 * B ^ 2 + 17 * V ^ 2 - H := by
  linarith only [hi, hh, hm, hq]

/-- The lower bound (EV15) with the original weak penalty in (RE11). -/
theorem self_ev_fifteen (M D : Fin 7 → ℝ) (b v : 𝔽) (ℓ : ℝ)
    {w a : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 0.059) (ha : 0 ≤ a) :
    let m := Real.sqrt w
    let t := a / (1 - m)
    let a₁ := a * (1 + 0.83 * m)
    let μ := M (Fin.last 6)
    let B := D (Fin.last 6)
    let V := μ + 0.2 * B
    let R := (0.15 * B ^ 2 + 6.5 * μ ^ 2) / 0.03857
    let h := 0.69 * B - 3.5 * V
    let K := 0.45 * B + 1.5 * V
    let Uv := h * μ + K * B / 14
    let Ub := (21 / 8 * h * B + K * (μ + B)) / 14 - Uv / 5
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let P := selfREPenalty ℓ w 1.644 8.5 (selfWeakMoment M) (selfWeakMoment D)
    (-0.50 : ℝ) * R * ‖j‖ ^ 2 + 0.005 * B ^ 2 + 15.43 * V ^ 2 +
      (g * (0.5837 * B ^ 2 - 1.855 * B * V + 1.73 * V ^ 2) - 0.0002 * g * |B * V|) +
      (a₁ - g) * (0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14) +
      t * ℓ * (2.8125 * B ^ 2 + 6.72 * μ ^ 2) ≤
        t * P - 62.5 * ⟪Ub • b + Uv • v, j⟫ + 0.005 * B ^ 2 + 17 * V ^ 2 -
          σ / (1 + 0.53 * σ) * (Real.sqrt 0.8 * |B| + Real.sqrt 0.83 * |V|) ^ 2 := by
  intro m t a₁ μ B V R h K Uv Ub j g σ P
  have hg : 0 ≤ g := by unfold g; positivity
  have hs : 0 ≤ σ := by unfold σ; positivity
  have hs' : σ ≤ 0.60 * g := by unfold σ g; linarith only [sq_nonneg ‖v‖]
  exact ev_collect (self_ev_fourteen B μ b v) (self_ev_loss B V hs hs')
    (self_ev_weak M D ℓ hw hw' ha) (self_ev_round B μ hg)

end HarmonicMap
