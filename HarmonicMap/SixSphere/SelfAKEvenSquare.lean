module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKThree
public import HarmonicMap.SixSphere.SelfAKCubicSquare
import Mathlib.Tactic.Linarith

/-!
# The angular bound with the shifted squares

III.5A.3 of `main.tex`. Combine the two-weight completion with the angular and
constant terms of (5A.3) before integrating over height.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two angular squares in (5A.2) survive the estimate (5A.3) for every slice. -/
theorem self_ak_even_square (b : 𝔽 → 𝔽) (hb : Continuous (fun η : 𝕋 => b η))
    (v S N : 𝕄) (hv : vᵀ = v) (hv₀ : v.trace = 0)
    (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    {p t : ℝ} (hk : 54 * ‖v‖ ≤ 7.114 * p) (ht₁ : 0 ≤ t) (ht₂ : t ≤ 26.775) (h : ℝ) :
    let T := (54 : ℝ) • v
    let A := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let W := T - (t / 2) • S
    let J := ∫ η : 𝕋, selfAKTheta T η * ⟪selfAKLinear A η, selfAKLinear A η⟫ ∂σ
    let a := Real.sqrt 3 * (1 / 2)
    let B := degreePart 5 3 b
    let P := selfAKProduct T A
    let C := selfAKCubic T A W (1 / 2)
    let q := ∑ k, degreeStep 5 2 k (harmonicProj 5 3 (fun η : 𝕋 => b η k))
    let ψ := (Real.sqrt 3 / 2)⁻¹ • q
    ∃ X Y : 𝕄, Xᵀ = X ∧ X.trace = 0 ∧ Yᵀ = Y ∧ Y.trace = 0 ∧
      ψ = harmonicProj 5 2 (fun η : 𝕋 => selfAKTheta X η) ∧ ‖ψ‖ = ‖X‖ ∧
      let B₁ := fun η : 𝕋 => selfAKLower X η
      let B₂ := fun η => B η - B₁ η
      let L := fun η : 𝕋 => selfAKLower Y η
      let C₁ := fun η : 𝕋 => L η + a • selfAKLower W η
      let C₂ := fun η => P η - L η
      let E := fun η => 150 * ‖B₁ η‖ ^ 2 + 100 * ‖B₂ η‖ ^ 2 + 2 * ⟪C η, B η⟫
      let S₁ := fun η => 150 * ‖B₁ η + (150 : ℝ)⁻¹ • C₁ η‖ ^ 2
      let S₂ := fun η => 100 * ‖B₂ η + (100 : ℝ)⁻¹ • C₂ η‖ ^ 2
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η, ⟪B₂ η, selfAKLower U η⟫ ∂σ) = 0) ∧
      (∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
        (∫ η, ⟪C₂ η, selfAKLower U η⟫ ∂σ) = 0) ∧
      Integrable E σ ∧ Integrable S₁ σ ∧ Integrable S₂ σ ∧
        0 ≤ (∫ η, S₁ η ∂σ) ∧ 0 ≤ (∫ η, S₂ η ∂σ) ∧
        selfAKEvenTerms v S N h p t +
          ((∫ η, S₁ η ∂σ) + (∫ η, S₂ η ∂σ)) + ‖Y‖ ^ 2 / 300 ≤
            54 * ‖v‖ ^ 2 + J + ∫ η, E η ∂σ := by
  intro T A W J a B P C q ψ
  let F := fun w => selfAKTheta T w • selfAKLinear A w
  have cL (X : 𝕄) : Continuous (Matrix.toEuclideanLin X) :=
    (Matrix.toEuclideanLin X).continuous_of_finiteDimensional
  have cF : Continuous F :=
    ((continuous_const (y := Real.sqrt 24)).mul (continuous_id.inner (cL T))).smul
      ((continuous_const (y := Real.sqrt 6)).smul (cL A))
  have hw : Wᵀ = W := by
    unfold W T
    rw [transpose_sub, transpose_smul, transpose_smul, hv, hs]
  have hz : W.trace = 0 := by
    unfold W T
    rw [trace_sub, trace_smul, trace_smul, hv₀, hs₀, smul_zero, smul_zero, sub_zero]
  obtain ⟨X, Y, hx, hx₀, hy, hy₀, hp, hn', hi⟩ := self_ak_cubic_square b F hb cF W hw hz a
  refine ⟨X, Y, hx, hx₀, hy, hy₀, hp, hn', ?_⟩
  intro B₁ B₂ L C₁ C₂ E S₁ S₂
  obtain ⟨hB, hR, iE, i₁, i₂, l, l', hq⟩ := hi
  refine ⟨hB, hR, iE, i₁, i₂, l, l', ?_⟩
  let I := ∫ η, ‖P η‖ ^ 2 ∂σ
  let G := ∫ η, ‖C η‖ ^ 2 ∂σ
  have he : (∫ η, E η ∂σ) + (I / 100 + (G - I) / 150) =
      (∫ η, S₁ η ∂σ) + (∫ η, S₂ η ∂σ) + ‖Y‖ ^ 2 / 300 := hq
  have hj : selfAKEvenTerms v S N h p t ≤
      54 * ‖v‖ ^ 2 + (J - (I / 100 + (G - I) / 150)) :=
    self_ak_three v S N hv hv₀ hs hs₀ hn hk ht₁ ht₂ h
  linarith only [he, hj]

end HarmonicMap
