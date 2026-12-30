module

public import HarmonicMap.SixSphere.SelfG16Moment
import HarmonicMap.SixSphere.SelfWRFiveLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evaluation of the low quadratic for the even average

III.4B.1, `main.tex` lines 14114–14161, with (AE) at lines 10846–10848.
The four normalized radius moments determine the coefficient of the
trace deficit. Expand this term separately from the unweighted terms.
-/

public section

namespace HarmonicMap

/-- The low part of (WR5) after evaluating the radius moments in the integral of AF. -/
theorem self_wr_five_base (b μ h₀ : ℝ) (hh : 0 ≤ h₀) (hh' : h₀ ≤ 0.021) :
    let v := μ + 0.2 * b
    let Y := 10 * v
    let d : ℝ := 1.69
    let hy := 0.69 * b - 3.5 * v
    let K := 0.45 * b + 1.5 * v
    let M := 75 * Real.pi / 256
    let F₀ := μ - 21 / 8 * (1 / 7) * b
    let F₁ := 21 / 8 * b
    let A₀ := 31.25 * hy +
      (-31.25 / 7 + 10 * ((5 - 9 / 4 * 0.68 + 5 * 0.10) / 3 - 0.10)) * K
    let A₁ := 31.25 * 0.10 * hy + (21.25 - 31.25 / 7 * 0.10 + 20 * 0.10 + 10 * 0.10) * K
    let A₂ := (21.25 * 0.10 - 20 * 0.10) * K
    let I := M * (A₀ * F₀ + (A₀ * F₁ + A₁ * F₀) / 8 +
      (A₁ * F₁ + A₂ * F₀) * (3 / 80) + A₂ * F₁ / 64)
    0.405 * b ^ 2 + 39.8 * v ^ 2 + 1.385 * b ^ 2 - 0.578 * b * Y + 0.645 * Y ^ 2 ≤
      -83.68 * μ ^ 2 + 84.9 / 14 * μ * b + 0.7015 * b ^ 2 - 75 * d * μ * hy +
      37 * d / 14 * b * K - 6.25 * hy ^ 2 - 27 / 49 * K ^ 2 + 2 * (1 - h₀) * I := by
  intro v Y d hy K M F₀ F₁ A₀ A₁ A₂ I
  let D := 83771529 / 7168000 * M
  let E := -73766869 / 716800 * M
  let F := 847781 / 4480 * M
  let A := 24609033 / 1960000 - D
  let B := -9849289 / 98000 - E
  let C := 5529997 / 19600 - F
  have hM : 0.92038 < M ∧ M < 0.9204 := self_radial_reference_bounds
  have hD : 10.7 ≤ D := by unfold D; linarith only [hM.1]
  have hE : |E| ≤ 96 := by
    unfold E
    rw [abs_le]
    constructor <;> linarith only [hM.1, hM.2]
  have hF : 174 ≤ F := by unfold F; linarith only [hM.1]
  have hA : 1.794 ≤ A := by unfold A D; linarith only [hM.2]
  have hB : -5.83 ≤ B := by unfold B E; linarith only [hM.1]
  have hB' : B ≤ -5.73 := by unfold B E; linarith only [hM.2]
  have hC : 107.9 ≤ C := by unfold C F; linarith only [hM.2]
  have hI : -2 * I = D * b ^ 2 + E * b * v + F * v ^ 2 := by
    dsimp only [I, A₀, A₁, A₂, F₀, F₁, hy, K, v, D, E, F]
    ring
  have hL : -83.68 * μ ^ 2 + 84.9 / 14 * μ * b + 0.7015 * b ^ 2 - 75 * d * μ * hy +
      37 * d / 14 * b * K - 6.25 * hy ^ 2 - 27 / 49 * K ^ 2 =
      24609033 / 1960000 * b ^ 2 - 9849289 / 98000 * b * v + 5529997 / 19600 * v ^ 2 := by
    dsimp only [d, hy, K, v]
    ring
  refine (self_wr_five_low hA hB hB' hC hD hE hF hh hh' b v).trans_eq ?_
  rw [hL, show 2 * (1 - h₀) * I = (h₀ - 1) * (-2 * I) by ring, hI]
  dsimp only [A, B, C]
  ring

end HarmonicMap
