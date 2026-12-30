module

public import HarmonicMap.SixSphere.SelfHRMatrixRow
public import HarmonicMap.SixSphere.SelfHRFactors
public import HarmonicMap.SixSphere.SelfHRRadialOne
public import HarmonicMap.SixSphere.SelfHRRadialThree
public import HarmonicMap.SixSphere.SelfHRRadialFive
import Mathlib.Tactic.Positivity

/-!
# Low round projections as matrix norms

III.3B.3 and III.6A.1 of `main.tex`. The positive leading coefficients
fix the signs in (DE5). The factors act on the original first angular
column including its constant shift.
-/

open MeasureTheory Metric Set
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The three low odd round masses of the first angular column. -/
theorem self_hr_low {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (p : Fin 6 → ℕ → 𝓛) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 *
      ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
    let P := fun j i => harmonicProj 6 j (fun ξ : 𝕊 => ⟪u ξ, f i⟫)
    let C := fun (h : ℝ → ℝ) => Matrix.of (fun i j => ∫ z, h z * A z i j ∂ν)
    let d₁ := Real.sqrt (6 / 7)
    let d₃ := Real.sqrt (32 / 2079)
    let d₅ := Real.sqrt (32 / 2079 * (216 / 5577))
    let e₁ := fun z => r z / d₁
    let e₃ := fun z => r z * (z ^ 2 - 1 / 9) / d₃
    let e₅ := fun z => r z * (z ^ 4 - 6 / 13 * z ^ 2 + 3 / 143) / d₅
    let m := fun j => ∑ k, ‖p k j‖ ^ 2
    (∀ k j, Odd j → ∃ U : ℝ → 𝓗, selfCylProfile e (P j k.castSucc) U ∧
      selfCylProfile e (p k j) (fun z => (sphericalHarmonic 5 1).starProjection (U z))) →
    (∀ k j, p k j ∈ sphericalHarmonic 6 j) →
    m 1 = ‖C e₁‖ ^ 2 ∧ m 3 = ‖C e₃‖ ^ 2 ∧ m 5 = ‖C e₅‖ ^ 2 := by
  intro B a r Z ν y H A P C d₁ d₃ d₅ e₁ e₃ e₅ m hp hq
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have h₁ := self_hr_radial_one a ha
  have h₃ := self_hr_radial_three a ha
  have h₅ := self_hr_radial_five a ha
  refine ⟨?_, ?_, ?_⟩
  · exact self_hr_matrix_row hu e f (j := 0) (q := fun k => p k 1) (h := e₁) ⟨0, rfl⟩
      (show d₁⁻¹ ≠ 0 by unfold d₁; positivity) (fun v _ => self_hr_factor_one d₁ v)
      (fun k => hq k 1) (fun k => hp k 1 ⟨0, rfl⟩) (fun _ h => (Nat.not_lt_zero _ h).elim) h₁.1
  · exact self_hr_matrix_row hu e f (j := 2) (q := fun k => p k 3) (h := e₃) ⟨1, rfl⟩
      (show d₃⁻¹ ≠ 0 by unfold d₃; positivity) (self_hr_factor_three d₃)
      (fun k => hq k 3) (fun k => hp k 3 ⟨1, rfl⟩) h₃.1 h₃.2.1
  · exact self_hr_matrix_row hu e f (j := 4) (q := fun k => p k 5) (h := e₅) ⟨2, rfl⟩
      (show d₅⁻¹ ≠ 0 by unfold d₅; positivity) (self_hr_factor_five d₅)
      (fun k => hq k 5) (fun k => hp k 5 ⟨2, rfl⟩) h₅.1 h₅.2.1

end HarmonicMap
