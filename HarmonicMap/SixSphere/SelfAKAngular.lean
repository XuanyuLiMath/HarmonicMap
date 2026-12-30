module

public import HarmonicMap.SixSphere.SelfAKDot
public import HarmonicMap.SixSphere.SelfAKMixed
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two degree-one angular identities

III.5A.1 of `main.tex`. The same first-mode matrix and the same angular
quadratic give both pairings in (5A.1), also at zero spread.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Both angular identities (5A.1), with the size of the multiplier absorbed into T. -/
theorem self_ak_angular (T S N W : 𝕄) (ht : Tᵀ = T) (ht₀ : T.trace = 0)
    (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    (hw : Wᵀ = W) (hw₀ : W.trace = 0) (h : ℝ) :
    let θ := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin A w⟫
    let B := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 6 • Matrix.toEuclideanLin A w
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin W w⟫) • w -
        (Real.sqrt 6 * ‖w‖ ^ 2) • Matrix.toEuclideanLin W w)
    let M := (Real.sqrt 24 / 4) • T
    let m := fun A C : 𝕄 => (A * M * Cᵀ).trace
    (∫ η : 𝕋, θ T η * ⟪B P η, B P η⟫ ∂σ) =
      m S S + 2 * m N S + m N N - h * (T * Sᵀ).trace ∧
    Real.sqrt 3 * (∫ η : 𝕋, θ T η * ⟪B P η, H η⟫ ∂σ) =
      0.6 * m S W - m N W - 1.5 * h * (T * Wᵀ).trace := by
  intro θ B P H M m
  have hm (C : 𝕄) : (∫ η : 𝕋, θ T η * ⟪B P η, B C η⟫ ∂σ) = m P C := by
    refine (self_ak_linear T P C ht ht₀).trans ?_
    unfold m M
    rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  obtain ⟨h₁, h₂⟩ := self_ak_first T S N W ht ht₀ hn h
  refine ⟨(hm P).trans h₁, Eq.trans ?_ h₂⟩
  have cL (A : 𝕄) : Continuous fun η : 𝕋 => Matrix.toEuclideanLin A η :=
    (Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_subtype_val
  have cθ (A : 𝕄) : Continuous fun η : 𝕋 => θ A η :=
    continuous_const.mul (continuous_subtype_val.inner (cL A))
  have cB (A : 𝕄) : Continuous fun η : 𝕋 => B A η :=
    (continuous_const (y := Real.sqrt 6)).smul (cL A)
  have i₁ : Integrable (fun η : 𝕋 => θ T η * θ S η * θ W η) σ :=
    integrable_sphere_of_continuous 5 _ (((cθ T).mul (cθ S)).mul (cθ W))
  have i₂ : Integrable (fun η : 𝕋 => 2 * h * (θ T η * θ W η)) σ :=
    (integrable_sphere_of_continuous 5 _ ((cθ T).mul (cθ W))).const_mul (2 * h)
  have i₃ : Integrable (fun η : 𝕋 => θ T η * ⟪B P η, B W η⟫) σ :=
    integrable_sphere_of_continuous 5 _ ((cθ T).mul ((cB P).inner (cB W)))
  have i₄ : Integrable (fun η : 𝕋 =>
      θ T η * θ S η * θ W η - 2 * h * (θ T η * θ W η)) σ := i₁.sub i₂
  have he (η : 𝕋) : Real.sqrt 3 * (θ T η * ⟪B P η, H η⟫) =
      θ T η * θ S η * θ W η - 2 * h * (θ T η * θ W η) -
        θ T η * ⟪B P η, B W η⟫ := self_ak_dot T S N W hn h η
  rw [← integral_const_mul, integral_congr_ae (Filter.Eventually.of_forall he),
    integral_sub i₄ i₃, integral_sub i₁ i₂, integral_const_mul, hm,
    self_ak_triple T S W ht ht₀ hs hs₀ hw hw₀, self_ak_quadratic T W ht ht₀ hw hw₀]

end HarmonicMap
