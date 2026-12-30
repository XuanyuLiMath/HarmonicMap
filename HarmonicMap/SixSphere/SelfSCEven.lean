module

public import HarmonicMap.SixSphere.SelfAngularReflect
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Even tests on the linear current

III.5C.3 of `main.tex`. Reflect the complete linear integrand at once.
Both vector tests are even in the height coordinate.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- Only the even parts of the angular mean and first moment occur in the integral. -/
theorem self_sc_even (a : 𝔼) (ha : ‖a‖ = 1) (j : 𝔽) {V G A E F : ℝ → 𝔽}
    (cV : ContinuousOn V (Icc (-1) 1)) (cG : ContinuousOn G (Icc (-1) 1))
    (ca : Continuous A) (ce : Continuous E) (ea : ∀ t, A (-t) = A t)
    (ee : ∀ t, E (-t) = E t) (hf : ∀ t, F t = (1 / 2 : ℝ) • (V t + V (-t))) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let L := fun t => -2 * (8.67 + 1.02 * t ^ 2) * ⟪V t, j⟫ +
      (⟪V t, A t⟫ + ⟪G t, E t⟫)
    (∫ t, -2 * (8.67 + 1.02 * t ^ 2) * ⟪F t, j⟫ +
      (⟪F t, A t⟫ + ⟪(1 / 2 : ℝ) • (G t + G (-t)), E t⟫) ∂ν) = ∫ t, L t ∂ν := by
  intro ν L
  have hi : Integrable L ν := by
    apply self_pair_integrable a ha
    unfold L
    fun_prop
  have hr := self_angular_reflect a
  have hi' : Integrable (fun t => L (-t)) ν := hr.integrable_comp_of_integrable hi
  have he : (∫ t, L (-t) ∂ν) = ∫ t, L t ∂ν :=
    hr.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding L
  refine (self_pair_mean (H := fun t => -2 * (8.67 + 1.02 * t ^ 2) * ⟪F t, j⟫ +
    (⟪F t, A t⟫ + ⟪(1 / 2 : ℝ) • (G t + G (-t)), E t⟫)) hi hi' rfl he
    (ae_of_all _ fun t => ?_)).2
  simp only [hf, L, ea, ee, neg_sq, real_inner_smul_left, inner_add_left]
  ring

end HarmonicMap
