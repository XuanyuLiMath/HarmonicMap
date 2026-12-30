module

public import HarmonicMap.SixSphere.SelfXOOddPairing
public import HarmonicMap.SixSphere.SelfXOSecond
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The three low products

III.4D.2–3 of `main.tex`. After separating the weak errors,
the remaining odd pairing depends only on the cubic moment.
The signed product with the even mean has not been estimated.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The low part of the first integral in (XO), before multiplication by 62.5. -/
theorem self_xo_three_terms (a : 𝔼) (ha : ‖a‖ = 1) {U V : ℝ → 𝔽}
    (hu : ContinuousOn U (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (β Y α : ℝ) (m b j : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let μy := Y / 10 - 0.2 * β
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let Fy := fun z : ℝ => μy + 21 / 8 * (z ^ 2 - 1 / 7) * β
    let v := m + (0.2 : ℝ) • b
    let H := ∫ z, (z * (z ^ 2 - 3 / 7)) • V z ∂ν
    let C := fun z => α ^ 2 * z ^ 2 * ⟪U z, j⟫ - w z * Fy z * ⟪U z, j⟫ +
      α * (Fy z - w z) * z * ⟪V z, j⟫
    (∫ z, ⟪U z, j⟫ ∂ν) = ⟪m, j⟫ →
    14 * (∫ z, (z ^ 2 - 1 / 7) * ⟪U z, j⟫ ∂ν) = ⟪b, j⟫ →
    (∫ z, z • V z ∂ν) = 0 →
    (∫ z, C z ∂ν) = α ^ 2 * (⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ / 14) -
      (∫ z, w z * Fy z * ⟪U z, j⟫ ∂ν) + α * (2.175 * β - 1.5 * (Y / 10)) * ⟪H, j⟫ := by
  intro ν μy h K w Fy v H C hm hb hz
  let c := 2.175 * β - 1.5 * (Y / 10)
  let d := μy - 3 / 8 * β - h + K / 7
  let X := fun z => α ^ 2 * (z ^ 2 * ⟪U z, j⟫)
  let W := fun z => w z * Fy z * ⟪U z, j⟫
  let Z := fun z => α * ((c * z ^ 2 + d) * z * ⟪V z, j⟫)
  have ix : Integrable X ν := self_pair_integrable a ha (by unfold X; fun_prop)
  have iw : Integrable W ν := self_pair_integrable a ha (by unfold W w Fy; fun_prop)
  have iz : Integrable Z ν := self_pair_integrable a ha (by unfold Z; fun_prop)
  have it : Integrable (fun z => X z - W z) ν := ix.sub iw
  have he (z : ℝ) : C z = X z - W z + Z z := by
    have hd : Fy z - w z = c * z ^ 2 + d := by unfold Fy w c d K; ring
    unfold C X W Z
    rw [hd]
    ring
  simp_rw [he]
  rw [integral_add it iz, integral_sub ix iw]
  unfold X Z
  rw [integral_const_mul, integral_const_mul, self_xo_second a ha hu m b j hm hb,
    self_xo_odd_pairing a ha hv j c d hz, ← mul_assoc α c]

end HarmonicMap
