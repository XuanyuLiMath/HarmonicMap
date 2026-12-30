module

public import HarmonicMap.SixSphere.SelfHTQuadratic
public import HarmonicMap.SixSphere.SelfHTTheta
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scaling the high-degree multiplier

III.5B.1 of `main.tex`. Return to the matrix of (5A.1) without
normalizing the zero matrix.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The quadratic comparison on one component in the coordinates of (AX5). -/
theorem self_ht_scaled (v : 𝕄) (hv : vᵀ = v) (hv₀ : v.trace = 0)
    {p : ℝ} (hk : 54 * ‖v‖ ≤ 7.114 * p) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (y : 𝓛) :
    let k := 54 * ‖v‖
    let D := fun (φ ψ : 𝓛) =>
      ∫ η : 𝕋, selfAKTheta ((54 : ℝ) • v) η * φ η * ψ η ∂σ
    let X := fun i => (sphericalHarmonic 5 i).starProjection y
    let R := y - X 0 - X 1 - X 2 - X 3
    D (X 1) (X 1) + 2 * D (X 1) (X 3) + 2 * D (X 0) (X 2) ≤
      D y y + 11.5 * p * ‖X 2‖ ^ 2 + 12.75 * p * ‖X 3‖ ^ 2 +
      100 * ‖X 4‖ ^ 2 + 160 * ‖X 5‖ ^ 2 + Real.sqrt 20 * k * ‖R‖ ^ 2 := by
  intro k D X R
  by_cases hz : v = 0
  · subst v
    simp only [D, self_ht_theta_zero, zero_mul, integral_zero, mul_zero, zero_add]
    unfold k
    positivity
  let T := (Real.sqrt 24 / ‖v‖) • v
  obtain ⟨h₁, h₂, h₃, ht⟩ := self_ht_theta v hv hv₀ hz
  let J := fun (φ ψ : 𝓛) =>
    ∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ
  have hd (φ ψ : 𝓛) : D φ ψ = k * J φ ψ := by
    unfold D J
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun η => ?_
    dsimp only
    rw [← ht η, ← mul_assoc, ← mul_assoc]
  have h := self_ht_quadratic T h₁ h₂ h₃ (by positivity) hk hp hp' y
  rw [hd, hd, hd, hd, mul_left_comm 2 k, mul_left_comm 2 k, ← mul_add, ← mul_add]
  exact h

end HarmonicMap
