module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Mean costs in the cylinder coordinates

III.4G.4 of `main.tex`. Undo the shift in the quadratic profile to
express both mean costs in the coordinates of (RE11).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The integrated mean cost equals the weighted sum of the two residual masses. -/
theorem self_wz_mean_cost (n : 𝔼) (hn : ‖n‖ = 1) {y₀ : ℝ → ℝ}
    (hy : ContinuousOn y₀ (Icc (-1) 1)) (μ₀ β α W s : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), n⟫ : ℝ))
    let Y := 10 * (μ₀ + 0.2 * β)
    let e₀ := fun z => (y₀ z - y₀ (-z)) / 2 - α * z
    let η₀ := fun z => (y₀ z + y₀ (-z)) / 2 - selfWRSixF β Y (z ^ 2)
    let η := fun z => (y₀ z + y₀ (-z)) / 2 - (μ₀ + 21 / 8 * (z ^ 2 - 1 / 7) * β)
    (∫ z, (W + 6 * s) * e₀ z ^ 2 + 36 * s * η₀ z ^ 2 ∂ν) =
      (W + 6 * s) * (∫ z, e₀ z ^ 2 ∂ν) + 36 * s * (∫ z, η z ^ 2 ∂ν) := by
  intro ν Y e₀ η₀ η
  have hη : η₀ = η := by
    funext z
    unfold η₀ η selfWRSixF Y
    ring
  have hy' : ContinuousOn (fun z => y₀ (-z)) (Icc (-1) 1) :=
    hy.comp continuous_neg.continuousOn fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have ce : ContinuousOn e₀ (Icc (-1) 1) :=
    ((hy.sub hy').div_const 2).sub (continuousOn_const.mul (continuousOn_id' _))
  have cη : ContinuousOn η (Icc (-1) 1) :=
    ((hy.add hy').div_const 2).sub
      (show ContinuousOn (fun z => μ₀ + 21 / 8 * (z ^ 2 - 1 / 7) * β) (Icc (-1) 1) by fun_prop)
  have ie : Integrable (fun z => e₀ z ^ 2) ν := self_pair_integrable n hn (ce.pow 2)
  have iη : Integrable (fun z => η z ^ 2) ν := self_pair_integrable n hn (cη.pow 2)
  rw [hη, integral_add (ie.const_mul (W + 6 * s)) (iη.const_mul (36 * s)),
    integral_const_mul, integral_const_mul]

end HarmonicMap
