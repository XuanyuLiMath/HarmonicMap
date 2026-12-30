module

public import HarmonicMap.SixSphere.SelfXOProduct
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Removing the weighted projection from the weak product

III.4D.3 of `main.tex`. The signed contribution of the strong
moments is evaluated before estimating the weighted remainder.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Evaluate the projected product in the coordinates b and v. -/
theorem self_xo_product_split (a : 𝔼) (ha : ‖a‖ = 1) (β Y m b : ℝ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let μy := Y / 10 - 0.2 * β
    let h := 0.69 * β - 3.5 * (Y / 10)
    let K := 0.45 * β + 1.5 * (Y / 10)
    let w := fun z : ℝ => h + (z ^ 2 - 1 / 7) * K
    let Fy := fun z : ℝ => μy + 21 / 8 * (z ^ 2 - 1 / 7) * β
    let Uv := h * μy + K * β / 14
    let Ub := (21 / 8 * h * β + K * (μy + β)) / 14 - Uv / 5
    let P := fun z : ℝ => m + ((1 - z ^ 2)⁻¹ - 5 / 4) * b
    (∫ z, w z * Fy z * (f z - P z) ∂ν) =
      (∫ z, w z * Fy z * f z ∂ν) - (Ub * b + Uv * (m + 0.2 * b)) := by
  intro ν μy h K w Fy Uv Ub P
  let D := fun z : ℝ => (1 - z ^ 2)⁻¹ - 1.45
  have hi : Integrable (fun z => w z * Fy z * f z) ν :=
    self_pair_integrable a ha (by unfold w Fy; fun_prop)
  let v := m + 0.2 * b
  obtain ⟨i₀, i₁, hu, hv⟩ := self_xo_product a ha β Y
  have hD : Integrable (fun z => w z * Fy z * D z * b) ν := i₁.mul_const b
  have hV : Integrable (fun z => w z * Fy z * v) ν := i₀.mul_const v
  have hP : Integrable (fun z => w z * Fy z * D z * b + w z * Fy z * v) ν := hD.add hV
  have he (z : ℝ) : w z * Fy z * (f z - P z) =
      w z * Fy z * f z - (w z * Fy z * D z * b + w z * Fy z * v) := by
    unfold D P v
    ring
  simp_rw [he]
  rw [integral_sub hi hP, integral_add hD hV, integral_mul_const, integral_mul_const,
    show (∫ z, w z * Fy z * D z ∂ν) = Ub from hv, show (∫ z, w z * Fy z ∂ν) = Uv from hu]

end HarmonicMap
