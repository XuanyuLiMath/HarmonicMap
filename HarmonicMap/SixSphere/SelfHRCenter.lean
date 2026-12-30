module

public import HarmonicMap.SixSphere.SelfHRContinuous
public import HarmonicMap.SixSphere.SelfHRTranslate
public import HarmonicMap.SixSphere.SelfHRShift
public import HarmonicMap.SixSphere.SelfHRLow
public import HarmonicMap.SixSphere.SelfHRFirstEntry
public import HarmonicMap.Defs.SixSphere
import Mathlib.Tactic.FunProp

/-!
# Centering the first angular matrix

III.3B.3 and III.6A.1 of `main.tex`. Use the three normalized radial factors
of (DE5). The degree-one coefficient vanishes after subtracting the
diagonal matrix. Only the cubic shift is included in (RE11).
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

/-- The three translations in (DE5), including the exact vanishing at degree one. -/
theorem self_hr_center {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hα : ∀ i, 0 ≤ α i) (hs : 0 ≤ firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i)
    (hsq : ∀ i, α i ^ 2 = firstHarmonicMass u * x i) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := fun (k : Fin 6) ξ => (⟪u ξ, f k.castSucc⟫ : ℝ)
    let H := fun k ξ => (y k ξ - y k (-ξ)) / 2
    let A := fun t => Matrix.of (fun i j : Fin 6 => Real.sqrt 6 *
      ∫ η : 𝕋, H i (Z t η) * (η : 𝔽) j ∂σ)
    let M := 75 * Real.pi / 256
    let D := Matrix.diagonal (fun i : Fin 6 => Real.sqrt 6 / (7 * M) * α i.castSucc)
    let T := fun z => A z - D
    let C := fun (Y : ℝ → 𝕄) (h : ℝ → ℝ) => Matrix.of (fun i j => ∫ z, h z * Y z i j ∂ν)
    let d₁ := Real.sqrt (6 / 7)
    let d₃ := Real.sqrt (32 / 2079)
    let d₅ := Real.sqrt (32 / 2079 * (216 / 5577))
    let e₁ := fun z => r z / d₁
    let e₃ := fun z => r z * (z ^ 2 - 1 / 9) / d₃
    let e₅ := fun z => r z * (z ^ 4 - 6 / 13 * z ^ 2 + 3 / 143) / d₅
    let k := (99 : ℝ) / 128
    let c := Real.sqrt (16 * firstHarmonicMass u / 6237)
    let L := Matrix.diagonal (fun i : Fin 6 => c * k * Real.sqrt (x i.castSucc))
    let ψ₁ := M / d₁
    let ψ₅ := 9 * M / (11440 * d₅)
    C T e₁ = 0 ∧ C A e₁ = ψ₁ • D ∧ C A e₃ = C T e₃ + L ∧ C A e₅ = C T e₅ + ψ₅ • D := by
  intro B a r Z ν y H A M D T C d₁ d₃ d₅ e₁ e₃ e₅ k c L ψ₁ ψ₅
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hc : ContinuousOn A (Icc (-1) 1) := self_hr_continuous hu e f
  have ht (h : ℝ → ℝ) (hh : Continuous h) : C A h = C T h + (∫ t, h t ∂ν) • D :=
    self_hr_translate a ha hc D hh
  have hh (i : Fin 6) := self_hr_shift hs (hx i.castSucc) (hα i.castSucc) (hsq i.castSucc)
  have hr : Continuous r := by unfold r; fun_prop
  have h₁ : C A e₁ = ψ₁ • D := by
    ext i j
    change (∫ t, (r t / d₁) * A t i j ∂ν) = ψ₁ * D i j
    have h : (∫ t, r t * A t i j ∂ν) =
        if i = j then Real.sqrt 6 * (α i.castSucc / 7) else 0 :=
      self_hr_first_entry hu e f hA i j
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div, h]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      unfold D
      rw [Matrix.diagonal_apply_eq]
      exact (hh i).1.symm
    · simp only [D, ite_eq_right hij, zero_div, Matrix.diagonal_apply_ne _ hij, mul_zero]
  have h₃ : (∫ t, e₃ t ∂ν) • D = L := by
    rw [show (∫ t, e₃ t ∂ν) = M / (72 * d₃) from (self_hr_radial_three a ha).2.2]
    ext i j
    change M / (72 * d₃) * D i j = L i j
    by_cases hij : i = j
    · subst j
      simp only [D, L, Matrix.diagonal_apply_eq]
      exact (hh i).2
    · simp only [D, L, Matrix.diagonal_apply_ne _ hij, mul_zero]
  refine ⟨?_, h₁, ?_, ?_⟩
  · have h := ht e₁ (hr.div_const _)
    rw [h₁, show (∫ t, e₁ t ∂ν) = ψ₁ from (self_hr_radial_one a ha).2] at h
    exact add_right_cancel (h.symm.trans (zero_add _).symm)
  · rw [ht e₃ (by unfold e₃; fun_prop), h₃]
  · rw [ht e₅ (by unfold e₅; fun_prop),
      show (∫ t, e₅ t ∂ν) = ψ₅ from (self_hr_radial_five a ha).2.2]

end HarmonicMap
