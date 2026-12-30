module

public import HarmonicMap.SixSphere.SelfMJRow
public import HarmonicMap.SixSphere.SelfMIFI6
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The symmetric radial estimate

III.6B.4 and III.7C.1 of `main.tex`. Integrate in signed height.
The potential charges depend on its square.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integrated (FI6) with the derivative weight lowered to 0.885. -/
theorem self_mj_sym (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    {p ν ξ ζ : ℝ} (hp : 0 ≤ p) (hν : 0 ≤ ν) (hξ : 0 ≤ ξ) (hζ : ξ ≤ ζ)
    (β u g Y Z : ℝ)
    (hη : 0.885 ≤ 1 - 8.30 * (0.60 * ν + 0.98 * ξ + 0.63 * ζ)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let V := fun t : ℝ => selfETSym p β (Real.sqrt (1 - t ^ 2)) - u
    let m := 4 - 4 * β - u - g * (17 * Y + 24 * Z) + selfMIMin p ν ξ ζ
    0 ≤ selfMGEnergy ρ W D →
      selfMJRow ρ 0.885 m W D +
        (8.30 * (0.60 * ν + 0.98 * ξ + 0.63 * ζ) * selfMGEnergy ρ W D +
          3 * ν * selfMJMass ρ selfLGSym W + 2 * ξ * selfMJMass ρ selfLYLower W +
          ζ * selfMJMass ρ selfLYUpper W + g * (17 * Y + 24 * Z) * (∫ t, W t ^ 2 ∂ρ)) ≤
      ∫ t, selfMJEntry t (W t) (D t) (V t) ∂ρ := by
  intro ρ V m hE
  have hv : ContinuousOn V (Icc (-1) 1) := by unfold V selfETSym; fun_prop
  have hP : Continuous selfLGSym := by unfold selfLGSym; fun_prop
  have hQ : Continuous selfLYLower := by unfold selfLYLower; fun_prop
  have hS : Continuous selfLYUpper := by unfold selfLYUpper; fun_prop
  have hb : ∀ t : ℝ, 0 ≤ 1 - t ^ 2 →
      m ≤ V t - 3 * ν * selfLGSym (t ^ 2) - 2 * ξ * selfLYLower (t ^ 2) -
        ζ * selfLYUpper (t ^ 2) - g * (17 * Y + 24 * Z) := by
    intro t ht
    have hr := Real.sqrt_nonneg (1 - t ^ 2)
    have hr' : Real.sqrt (1 - t ^ 2) ≤ 1 := by
      nlinarith only [Real.sq_sqrt ht, sq_nonneg t]
    have he : 1 - Real.sqrt (1 - t ^ 2) ^ 2 = t ^ 2 := by linarith only [Real.sq_sqrt ht]
    have h := self_mi_fi6 hp hr hr' hν hξ hζ β u g Y Z
    unfold selfMISym at h
    rw [he] at h
    exact h
  exact self_mj_row a ha hw hd hv hP hQ hS
    (3 * ν) (2 * ξ) ζ (g * (17 * Y + 24 * Z)) m
    (8.30 * (0.60 * ν + 0.98 * ξ + 0.63 * ζ)) 0.885 hb hη hE

end HarmonicMap
