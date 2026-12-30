module

public import HarmonicMap.SixSphere.SelfAdjacentAlgebra
public import HarmonicMap.Sphere.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Collecting the strong profiles in (2B.2)

III.2B.3, `main.tex` lines 11090–11151. The two strong moments
and the correction vector can be chosen independently here.
The coefficient E is free because it multiplies the length zero.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- Pointwise form with the zero-mean linear height displayed on the left side. -/
theorem self_adjacent_combine (p w b v j E : 𝔽) (M L t g Tr G N : ℝ)
    (hu : g - 1 + N / 2 = 0) :
    let d := fun m : ℝ => 8 + m * t ^ 2
    let D := fun m : ℝ => 2 * (8 - m) + 4 * m * t ^ 2
    let A := fun m : ℝ => (1 - 7 * t ^ 2) * D m + 2 * t ^ 2 * (1 - t ^ 2) * (4 * m)
    let P := fun m => 3 * d m - A m
    let q := fun c : 𝔽 => (⟪p, c⟫ : ℝ) - ⟪w, c⟫
    let W := fun c m => P m * q c + (10 * d m - P m) * ⟪w, c⟫ * (g - 1) +
      (P m - 8 * d m) * q c * (g - 1) +
      2 * d m * q c * Tr - 2 * t * D m * q c * G
    let d₁ := (8 + 1.5 * t ^ 2) • b + (8 : ℝ) • v
    let D₁ := (13 + 6 * t ^ 2) • b + (16 : ℝ) • v
    let P₁ := (11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2) • b + (8 + 112 * t ^ 2) • v
    let J := E - (10 : ℝ) • d₁ + P₁ - M • j + L • j
    let B := p - w
    let a := -75 * 1.69 - 2 * (8.67 + 1.02 * t ^ 2)
    let R := -75 * 1.69 * ⟪p, j⟫ - 2 * (8.67 + 1.02 * t ^ 2) * ⟪p, j⟫ +
      (M * ⟪p, j⟫ * g - L * ⟪w, j⟫ * g)
    let Lin := a * ⟪B, j⟫ + (⟪B, M • j + P₁⟫ + ⟪w, E⟫ * (g - 1))
    let Adj := 1 / 2 * ⟪w, J⟫ * N + ⟪B, M • j + P₁ - (8 : ℝ) • d₁⟫ * (g - 1) +
      2 * ⟪B, d₁⟫ * Tr - 2 * t * ⟪B, D₁⟫ * G
    R + W b 1.5 + W v 0 - (a + M - L) * ⟪w, j⟫ = Lin + Adj := by
  intro d D A P q W d₁ D₁ P₁ J B a R Lin Adj
  have hd : d₁ = d 1.5 • b + d 0 • v := by simp [d, d₁]
  have hD : D₁ = D 1.5 • b + D 0 • v := by
    have h₁ : D 1.5 = 13 + 6 * t ^ 2 := by unfold D; ring
    have h₂ : D 0 = 16 := by unfold D; ring
    rw [h₁, h₂]
  have hP : P₁ = P 1.5 • b + P 0 • v := by
    have h₁ : P 1.5 = 11 + 77.5 * t ^ 2 + 54 * (t ^ 2) ^ 2 := by
      unfold P A d D
      ring
    have h₂ : P 0 = 8 + 112 * t ^ 2 := by unfold P A d D; ring
    rw [h₁, h₂]
  have hN : N = 2 * (1 - g) := by linarith only [hu]
  simp only [R, W, Lin, Adj, B, J, q, hN, hd, hD, hP, inner_sub_left, inner_add_right,
    inner_sub_right, real_inner_smul_right, a]
  ring

end HarmonicMap
