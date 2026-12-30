module

public import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The second moment of the even average

III.4D.2–3 of `main.tex`. The constant and quadratic
moments determine the coefficient of the signed first product.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The second moment in the coordinates b and v used in (XO). -/
theorem self_xo_second (a : 𝔼) (ha : ‖a‖ = 1) {U : ℝ → 𝔽}
    (hu : ContinuousOn U (Icc (-1) 1)) (m b j : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let v := m + (0.2 : ℝ) • b
    (∫ z, ⟪U z, j⟫ ∂ν) = ⟪m, j⟫ →
    14 * (∫ z, (z ^ 2 - 1 / 7) * ⟪U z, j⟫ ∂ν) = ⟪b, j⟫ →
    (∫ z, z ^ 2 * ⟪U z, j⟫ ∂ν) = ⟪(0.6 : ℝ) • b + (2 : ℝ) • v, j⟫ / 14 := by
  intro ν v hm hb
  have i : Integrable (fun z => ⟪U z, j⟫) ν := self_pair_integrable a ha (by fun_prop)
  have ix : Integrable (fun z => z ^ 2 * ⟪U z, j⟫) ν :=
    self_pair_integrable a ha (by fun_prop)
  simp_rw [sub_mul] at hb
  rw [integral_sub ix (i.const_mul _), integral_const_mul, hm] at hb
  simp only [v, inner_add_left, real_inner_smul_left]
  linarith only [hb]

end HarmonicMap
