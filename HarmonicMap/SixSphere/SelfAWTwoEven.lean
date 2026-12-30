module

public import HarmonicMap.Defs.SelfAW
public import HarmonicMap.SixSphere.SelfAWTwoIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The even degree-two source

III.4C.3, `main.tex` lines 14808–14834. The exact rational
coefficients of F + C₋₁/108 permit charging the residual quadratic
term directly to its fourth moment in squared height.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Radial cost of the even source in the direction θ. -/
theorem self_aw_two_even (a : 𝔼) (ha : ‖a‖ = 1) (b v : ℝ)
    {η : ℝ → ℝ} (hc : ContinuousOn η (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    let Y := 10 * v
    (∫ t, η t ∂ν) = 0 → (∫ t, q t * η t ∂ν) = 0 →
    (∫ t, (selfWRSixF b Y (t ^ 2) + selfAWC (-1) b Y (t ^ 2) / 108 + η t) ^ 2 ∂ν) ≤
      0.225 * b ^ 2 + 0.25 * v ^ 2 + 1.01 * (∫ t, η t ^ 2 ∂ν) := by
  intro ν q Y h₀ hq
  let A := -19543 / 42000 * b - 23633 / 75600 * v
  let B := 137801 / 50400 * b + 5927 / 30240 * v
  let C := b / 1920 + v / 576
  have he (x : ℝ) : selfWRSixF b Y x + selfAWC (-1) b Y x / 108 = A + B * x + C * x ^ 2 := by
    dsimp only [selfWRSixF, selfAWC, selfWRSixA, Y, A, B, C]
    ring
  simp only [he]
  refine (self_aw_two_integral a ha A B C hc h₀ hq).trans (add_le_add ?_ le_rfl)
  unfold A B C
  linarith only [sq_nonneg b, sq_nonneg v, sq_nonneg (b - 3 * v)]

end HarmonicMap
