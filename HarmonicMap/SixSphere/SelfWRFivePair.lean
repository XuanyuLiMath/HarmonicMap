module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.SixSphere.SelfWRFiveIntegral
import HarmonicMap.SixSphere.SelfWRFiveBase
import Mathlib.Tactic.Ring

/-!
# Low terms of the even average with the radius pairing

III.4B.1, `main.tex` lines 14136–14161. Expand the two factors in
squared height to apply the four radius moments and the low bound.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1

/-- The low quadratic of (WR5), retaining the integral against the signed height law. -/
theorem self_wr_five_pair (a : 𝔼) (ha : ‖a‖ = 1) (b μ h₀ : ℝ) (hh : 0 ≤ h₀)
    (hh' : h₀ ≤ 0.021) :
    let ν := (sphereMeasure 𝔼).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let v := μ + 0.2 * b
    let Y := 10 * v
    let d : ℝ := 1.69
    let hy := 0.69 * b - 3.5 * v
    let K := 0.45 * b + 1.5 * v
    let I := ∫ t, Real.sqrt (1 - t ^ 2) * selfWRSixA b Y (t ^ 2) * selfWRSixF b Y (t ^ 2) ∂ν
    0.405 * b ^ 2 + 39.8 * v ^ 2 + 1.385 * b ^ 2 - 0.578 * b * Y + 0.645 * Y ^ 2 ≤
      -83.68 * μ ^ 2 + 84.9 / 14 * μ * b + 0.7015 * b ^ 2 - 75 * d * μ * hy +
      37 * d / 14 * b * K - 6.25 * hy ^ 2 - 27 / 49 * K ^ 2 + 2 * (1 - h₀) * I := by
  intro ν v Y d hy K I
  let F₀ := μ - 21 / 8 * (1 / 7) * b
  let F₁ := 21 / 8 * b
  let A₀ := 31.25 * hy +
    (-31.25 / 7 + 10 * ((5 - 9 / 4 * 0.68 + 5 * 0.10) / 3 - 0.10)) * K
  let A₁ := 31.25 * 0.10 * hy + (21.25 - 31.25 / 7 * 0.10 + 20 * 0.10 + 10 * 0.10) * K
  let A₂ := (21.25 * 0.10 - 20 * 0.10) * K
  have hA (x : ℝ) : selfWRSixA b Y x = A₀ + A₁ * x + A₂ * x ^ 2 := by
    dsimp only [selfWRSixA, A₀, A₁, A₂, Y, hy, K]
    ring
  have hF (x : ℝ) : selfWRSixF b Y x = F₀ + F₁ * x := by
    dsimp only [selfWRSixF, F₀, F₁, Y, v]
    ring
  unfold I
  simp_rw [hA, hF]
  rw [self_wr_five_integral a ha A₀ A₁ A₂ F₀ F₁]
  exact self_wr_five_base b μ h₀ hh hh'

end HarmonicMap
