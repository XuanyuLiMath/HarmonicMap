module

public import HarmonicMap.SixSphere.SelfXOOddPairing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cubic pairing from the strong mean

III.4D.2–3 of `main.tex`. Insert the quadratic polynomial into
the product of the two strong averages. The constant part pairs
with the vanishing first moment.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The strong interaction contributes the coefficient 5.25 in (4D.1). -/
theorem self_xo_cross (a : 𝔼) (ha : ‖a‖ = 1) {U V : ℝ → 𝔽}
    (hu : ContinuousOn U (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1)) (b v : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := ∫ z, (z * (z ^ 2 - 3 / 7)) • V z ∂ν
    let g := fun z => U z - ((2.625 * z ^ 2 - 0.575) • b + v)
    (∫ z, z • V z ∂ν) = 0 →
    (∫ z, z * ⟪U z, V z⟫ ∂ν) = (∫ z, z * ⟪g z, V z⟫ ∂ν) + 2.625 * ⟪H, b⟫ := by
  intro ν H g hz
  let X := fun z => z * ⟪U z, V z⟫
  let Y := fun z => (2.625 * z ^ 2 + (-0.575)) * z * ⟪V z, b⟫
  let Z := fun z => (0 * z ^ 2 + 1) * z * ⟪V z, v⟫
  have hi : Integrable X ν := self_pair_integrable a ha (by unfold X; fun_prop)
  have hj : Integrable Y ν := self_pair_integrable a ha (by unfold Y; fun_prop)
  have hk : Integrable Z ν := self_pair_integrable a ha (by unfold Z; fun_prop)
  have ij : Integrable (fun z => X z - Y z) ν := hi.sub hj
  have hY : (∫ z, Y z ∂ν) = 2.625 * ⟪H, b⟫ :=
    self_xo_odd_pairing a ha hv b 2.625 (-0.575) hz
  have hZ : (∫ z, Z z ∂ν) = 0 * ⟪H, v⟫ := self_xo_odd_pairing a ha hv v 0 1 hz
  have he (z : ℝ) : z * ⟪g z, V z⟫ = X z - Y z - Z z := by
    simp only [g, X, Y, Z, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_comm (V z) b, real_inner_comm (V z) v]
    ring
  simp_rw [he]
  rw [integral_sub ij hk, integral_sub hi hj, hY, hZ, zero_mul, sub_zero, sub_add_cancel]

end HarmonicMap
