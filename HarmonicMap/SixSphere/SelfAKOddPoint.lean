module

public import HarmonicMap.SixSphere.SelfAKOddCost
public import HarmonicMap.SixSphere.SelfAKPhi
public import HarmonicMap.SixSphere.SelfAKPotential
import Mathlib.Tactic.Linarith

/-!
# Potential and angular estimate for the odd profile

III.5A.2 of `main.tex`. Add the potential from the radial derivative identity.
The shifted derivative squares and the derivative of the trace are unchanged.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The pointwise part of (AK1) including the cost of the shifted cubic. -/
theorem self_ak_odd_point (z : Fin 6 → ℝ) (hz : (diagonal z).trace = 0)
    (S N : 𝕄) (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    {p r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : ‖diagonal z‖ ≤ 7.114 * p)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (h : ℝ) :
    let s := r ^ 2
    let x := 1 - s
    let t := r * (26.775 + 3.519 * x - 0.14025 * x ^ 2)
    let T := diagonal z
    let θ := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin A w⟫
    let B := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 6 • Matrix.toEuclideanLin A w
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin S w⟫) • w -
        (Real.sqrt 6 * ‖w‖ ^ 2) • Matrix.toEuclideanLin S w)
    let F := fun w : 𝔽 => θ T w • B P w
    let C := fun η : 𝕋 => degreePart 5 3 F η + (Real.sqrt 3 * (-t / 4)) • H η
    let J := ∫ η : 𝕋, θ T η * ⟪B P η, B P η⟫ ∂σ
    let b := selfWRBc + 1.14 * s
    let ν := 0.8875 - 0.30 * (1 - r) ^ 2
    let L := selfWRBc * (ν * (6 - ν) + (8 - ν) * (1 - ν) * s) +
      1.14 * s * (ν * (8 - ν) + (10 - ν) * (1 - ν) * s)
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let D := r * (39.6812 - 9.8865 * x)
    let V := -6 * lam - D + 0.75 * (30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3)
    let φ := 0.2374 - 3.033 * (1 - r) + (1 - r) ^ 2 *
      (6.065 - 8.278 * r + 12.897 * r ^ 2 + 0.473 * r ^ 3 + 3.733 * r ^ 4)
    let Vₙ := (-4) * lam - D + (30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3)
    let U := L + b * r * x * (0.60 * (1 - r))
    0 ≤ φ ∧
    ((6.94 - 6.70 * p + 0.60 * x) * r + φ) * ‖S‖ ^ 2 + (13 * r + φ) * ‖N‖ ^ 2 -
      (D + 8.76 * p ^ 2 * r) * h ^ 2 ≤
    U * (‖S‖ ^ 2 + ‖N‖ ^ 2) + V * ‖S‖ ^ 2 + Vₙ * ‖N‖ ^ 2 - D * h ^ 2 +
      r * (J - (∫ η, ‖C η‖ ^ 2 ∂σ) / 155) := by
  intro s x t T θ B P H F C J b ν L k lam D V φ Vₙ U
  refine ⟨self_ak_phi hr hr', ?_⟩
  have h₁ : 10.2 * r + φ ≤ U + V := self_ak_potential hr hr'
  have h₂ : 10.76 * r ≤ Vₙ - V :=
    (self_ak_skew hr hr').1.trans (self_ak_skew hr hr').2
  have h₃ : (6.94 - 6.70 * p + 0.60 * x) * ‖S‖ ^ 2 + 13 * ‖N‖ ^ 2 - 8.76 * p ^ 2 * h ^ 2 ≤
      10.2 * ‖S‖ ^ 2 + (10.2 + 10.76) * ‖N‖ ^ 2 + J - (∫ η, ‖C η‖ ^ 2 ∂σ) / 155 :=
    self_ak_odd_cost z hz S N hs hs₀ hn hp hp' hk hr hr' h
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖S‖),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖N‖), mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖N‖),
    mul_le_mul_of_nonneg_left h₃ hr]

end HarmonicMap
