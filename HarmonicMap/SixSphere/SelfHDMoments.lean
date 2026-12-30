module

public import HarmonicMap.Defs.SelfHD
public import HarmonicMap.SixSphere.SelfHDFirst
public import HarmonicMap.SixSphere.SelfHDZero

/-!
# The mean, linear and mixed densities

III.5B of `main.tex`. Match the low projections with the
matrix and vector moments of Sections 5A, 5C and 5D.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Use the matrix at degree one and keep its signed coupling with degree three. -/
theorem self_hd_linear {F D' : 𝔽 → 𝔽} (hf : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ)
    (hd : Continuous fun η : 𝕋 => D' η) (z : ℝ) (T : 𝕄) (odd : Bool) :
    let x := fun i k => harmonicProj 5 i (fun η => F η k)
    let M := fun i => ∑ k, ‖x i k‖ ^ 2
    let j := fun i k => harmonicProj 5 i (fun η => currentOperator F η k)
    let C := fun i => ∑ k, ⟪j i k, x i k⟫
    let A := fun i => (selfModeU i)⁻¹ • ∑ k, degreeStep 5 (i + 1) k (x i k)
    let L := fun i => (selfModeV i)⁻¹ • ∑ k, degreeStep 5 (i - 1) k (x i k)
    let B := fun i => degreePart 5 i F
    let Q := fun i j => ∫ η : 𝕋, selfAKTheta T η * ⟪B i η, B j η⟫ ∂σ
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let κ := 1 + 0.10 * z ^ 2
    let lam := 5.1 * κ ^ 2 - 4.5 * 0.68 * κ
    let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let D := r * (39.6812 - 9.8865 * z ^ 2)
    let N := M 1 - ‖A 1‖ ^ 2 - ‖L 1‖ ^ 2
    let P₁ := lam * (C 1 - 5 * M 1) - D * M 1 + V * (N + 3 / 4 * ‖A 1‖ ^ 2)
    let m := ∑ k, ‖harmonicProj 5 1 (fun η => D' η k)‖ ^ 2
    let C₃ := if odd then 150 * ‖L 3‖ ^ 2 + 100 * (M 3 - ‖L 3‖ ^ 2) else 155 * M 3
    let I₁ := 2 * r * Q 1 3 - Real.sqrt 3 / 2 * V * ⟪A 1, L 3⟫
    (selfWRBc + 1.14 * s) * m + P₁ + r * (Q 1 1 + C₃) + I₁ = selfHDOne F D' z T odd := by
  intro x M j C A L B Q s r κ lam V D N P₁ m C₃ I₁
  have hm : m = ‖selfHDMatrix D'‖ ^ 2 / 6 := self_hd_first_mass hd
  let U := selfHDMatrix F
  have h : P₁ = selfAKDiagonal (selfAKSym U) (selfAKSkew U) (-U.trace / 6) z :=
    (self_hd_first hf z).2
  rw [hm, h, neg_div]
  rfl

/-- The normalized axis coefficients contract to the ordinary vector product of (LI). -/
theorem self_hd_mixed {F : 𝔽 → 𝔽} (hf : Continuous fun η : 𝕋 => F η) (z : ℝ) (T : 𝕄) :
    let x := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let A := (selfModeU 0)⁻¹ • ∑ k, degreeStep 5 1 k (x 0 k)
    let L := (selfModeV 2)⁻¹ • ∑ k, degreeStep 5 1 k (x 2 k)
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let Q := ∫ η : 𝕋, selfAKTheta T η * ⟪degreePart 5 0 F η, degreePart 5 2 F η⟫ ∂σ
    2 * r * Q - Real.sqrt 5 / 3 * V * ⟪A, L⟫ = selfHDMixed F z T := by
  intro x A L s r V Q
  obtain ⟨-, he, hm⟩ := self_hd_zero hf
  let W := ∫ η : 𝕋, F η ∂σ
  have hQ : Q = ∫ η : 𝕋, selfAKTheta T η * ⟪W, degreePart 5 2 F η⟫ ∂σ := by
    refine integral_congr_ae ?_
    filter_upwards [hm] with η h
    rw [h]
  unfold A L x
  rw [hQ, he]
  rfl

end HarmonicMap
