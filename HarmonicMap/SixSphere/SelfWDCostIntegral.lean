module

public import HarmonicMap.Defs.SelfWRFour
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# Integrability of the degree-two costs

III.4E.3 of `main.tex`. The angular, rotation and moment costs use
continuous coefficients on the closed height interval. The same
holds for the two projected profiles, including at the poles.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The combined cost at degree two is integrable for the signed height law. -/
theorem self_wd_cost_integral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a : 𝔼) (ha : ‖a‖ = 1) (β Y α p j : ℝ) {E O : ℝ → V}
    (he : ContinuousOn E (Icc (-1) 1)) (ho : ContinuousOn O (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let R := selfWRSixR β Y
    let l := α ^ 2
    let x := fun z : ℝ => z ^ 2
    let r := fun z => Real.sqrt (1 - x z)
    let D := fun z => selfWRSixD β Y (x z)
    let C := fun z => selfWRFourC β Y (x z)
    let qE := fun z => (31 - 20 * x z + 18 * x z ^ 2 - 6.5 * x z ^ 3) * R +
      (395 - 76.5 * x z) * l * x z
    let qO := fun z => (70 - 47 * x z + 29 * x z ^ 2 - 6 * x z ^ 3) * R +
      (417 - 134.5 * x z) * l * x z
    let Q := fun z => 62.5 * j * (Real.sqrt (l * x z) + 0.369 * Real.sqrt R)
    let Z := fun z => Q z ^ 2 / 8
    let A := fun z => r z * ((qE z + 37 * p ^ 2) * ‖E z‖ ^ 2 +
      (qO z + 52 * p ^ 2) * ‖O z‖ ^ 2)
    let M := fun z => ‖E z‖ ^ 2 + ‖O z‖ ^ 2
    Integrable (fun z => A z + (D z + 2.625 + 2.15) * M z -
      2 * α * z * C z * ⟪E z, O z⟫ + Z z * M z) ν := by
  intro ν R l x r D C qE qO Q Z A M
  have cx : Continuous x := continuous_id.pow 2
  have cr : Continuous r := by unfold r; fun_prop
  have cD : Continuous D := by unfold D selfWRSixD; fun_prop
  have cC : Continuous C := by unfold C selfWRFourC selfWRFourB; fun_prop
  have cE : Continuous qE := by unfold qE; fun_prop
  have cO : Continuous qO := by unfold qO; fun_prop
  have cZ : Continuous Z := by unfold Z Q; fun_prop
  have cA : ContinuousOn A (Icc (-1) 1) := by unfold A; fun_prop
  have cM : ContinuousOn M (Icc (-1) 1) := (he.norm.pow 2).add (ho.norm.pow 2)
  apply self_pair_integrable a ha
  fun_prop

end HarmonicMap
