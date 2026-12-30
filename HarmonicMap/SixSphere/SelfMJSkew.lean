module

public import HarmonicMap.SixSphere.SelfMJRow
public import HarmonicMap.SixSphere.SelfMIFI5
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The skew radial estimate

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

/-- Integrated (FI5) with the derivative weight lowered to 0.90. -/
theorem self_mj_skew (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    {p ν ζ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hν : 0 ≤ ν) (hζ : 0 ≤ ζ)
    (u g N : ℝ)
    (hη : 0.90 ≤ 1 - 8.30 * (0.15 * ν + (6 / 7) * ζ)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let V := fun t : ℝ => selfETSkew p (Real.sqrt (1 - t ^ 2)) - u
    let m := 25.7 - u - 645 * ν - (17800 / 7) * ζ - (460 / 7) * g * N
    0 ≤ selfMGEnergy ρ W D →
      selfMJRow ρ 0.90 m W D +
        (8.30 * (0.15 * ν + (6 / 7) * ζ) * selfMGEnergy ρ W D +
          1.25 * ν * selfMJMass ρ selfLGSkew W + (10 / 7) * ζ * selfMJMass ρ selfLYSkew W +
          (460 / 7) * g * N * (∫ t, W t ^ 2 ∂ρ)) ≤
      ∫ t, selfMJEntry t (W t) (D t) (V t) ∂ρ := by
  intro ρ V m hE
  have hv : ContinuousOn V (Icc (-1) 1) := by unfold V selfETSkew; fun_prop
  have hP : Continuous selfLGSkew := by unfold selfLGSkew; fun_prop
  have hQ : Continuous selfLYSkew := by unfold selfLYSkew; fun_prop
  have hb : ∀ t : ℝ, 0 ≤ 1 - t ^ 2 →
      m ≤ V t - 1.25 * ν * selfLGSkew (t ^ 2) - (10 / 7) * ζ * selfLYSkew (t ^ 2) -
        0 * selfLYSkew (t ^ 2) - (460 / 7) * g * N := by
    intro t ht
    have hr := Real.sqrt_nonneg (1 - t ^ 2)
    have hr' : Real.sqrt (1 - t ^ 2) ≤ 1 := by
      nlinarith only [Real.sq_sqrt ht, sq_nonneg t]
    have he : 1 - Real.sqrt (1 - t ^ 2) ^ 2 = t ^ 2 := by linarith only [Real.sq_sqrt ht]
    have h := self_mi_fi5 hp hp' hr hr' hν hζ u g N
    unfold selfMISkew at h
    rw [he] at h
    simpa only [zero_mul, sub_zero] using h
  simpa only [zero_mul, add_zero] using self_mj_row a ha hw hd hv hP hQ hQ
    (1.25 * ν) ((10 / 7) * ζ) 0 ((460 / 7) * g * N) m
    (8.30 * (0.15 * ν + (6 / 7) * ζ)) 0.90 hb hη hE

end HarmonicMap
