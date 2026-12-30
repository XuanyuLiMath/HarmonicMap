module

public import HarmonicMap.SixSphere.SelfMJRow
public import HarmonicMap.SixSphere.SelfMIFI7
public import HarmonicMap.SixSphere.SelfMJRadius
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The trace radial estimate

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

/-- Integrated (FI7) with the derivative weight lowered to 0.87. -/
theorem self_mj_trace (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    {p ν ξ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (l R u g Y H : ℝ) (hH : ∀ x ∈ Icc (0 : ℝ) 1, H ≤ selfMIH (p ^ 2) R ν ξ x)
    (hη : 0.87 ≤ 1 - 8.30 * (1.5 * ν + 0.40 * ξ)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let V := fun t : ℝ => selfETTrace p l R (Real.sqrt (1 - t ^ 2)) - u
    let m := 19.3158 - 8.216 * p ^ 2 - 28.08 * l - 14 * R - u - (37 - 10 * p) * l -
      44.5 * g * Y + H
    0 ≤ selfMGEnergy ρ W D →
      selfMJRow ρ 0.87 m W D +
        (8.30 * (1.5 * ν + 0.40 * ξ) * selfMGEnergy ρ W D +
          1.5 * ν * selfMJMass ρ selfLGTrace W + 2 * ξ * selfMJMass ρ selfLYTrace W +
          44.5 * g * Y * (∫ t, W t ^ 2 ∂ρ)) ≤
      ∫ t, selfMJEntry t (W t) (D t) (V t) ∂ρ := by
  intro ρ V m hE
  have hv : ContinuousOn V (Icc (-1) 1) :=
    (self_mj_radius p l R).continuousOn.sub continuousOn_const
  have hP : Continuous selfLGTrace := by unfold selfLGTrace; fun_prop
  have hQ : Continuous selfLYTrace := by unfold selfLYTrace; fun_prop
  have hb : ∀ t : ℝ, 0 ≤ 1 - t ^ 2 →
      m ≤ V t - 1.5 * ν * selfLGTrace (t ^ 2) - 2 * ξ * selfLYTrace (t ^ 2) -
        0 * selfLYTrace (t ^ 2) - 44.5 * g * Y := by
    intro t ht
    have hr := Real.sqrt_nonneg (1 - t ^ 2)
    have hr' : Real.sqrt (1 - t ^ 2) ≤ 1 := by
      nlinarith only [Real.sq_sqrt ht, sq_nonneg t]
    have he : 1 - Real.sqrt (1 - t ^ 2) ^ 2 = t ^ 2 := by linarith only [Real.sq_sqrt ht]
    have h := self_mi_fi7 hp hp' hr hr' l R u g ν ξ Y
    unfold selfMITrace at h
    rw [he] at h
    have hh := hH (t ^ 2) ⟨sq_nonneg _, by linarith only [ht]⟩
    simpa only [zero_mul, sub_zero] using (add_le_add le_rfl hh).trans h
  simpa only [zero_mul, add_zero] using self_mj_row a ha hw hd hv hP hQ hQ
    (1.5 * ν) (2 * ξ) 0 (44.5 * g * Y) m
    (8.30 * (1.5 * ν + 0.40 * ξ)) 0.87 hb hη hE

end HarmonicMap
