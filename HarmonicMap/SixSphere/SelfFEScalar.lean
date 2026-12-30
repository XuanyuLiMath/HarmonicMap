module

public import HarmonicMap.SixSphere.SelfFEApplied
public import HarmonicMap.SixSphere.SelfFEForm
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The scalar even angular average

III.5C.1–2 of `main.tex`. Use the lower kinetic coefficient of the
manuscript or the original coefficient in (W7).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The lower bound (FE2) for one coordinate of a smooth even profile. -/
theorem self_fe_scalar (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, F (-t) = F t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt F (D t / (1 - t ^ 2)) t)
    {c d : ℝ} (hc : 6.3536 ≤ c) (hp : 0.01 ≤ d) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let m := ∫ t, F t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * F t ∂ν)
    let v := m + 0.2 * b
    let f := fun t => F t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b)
    let g := fun t => D t - 21 / 4 * t * s t * b
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) * b
    let Δ := ∫ t, s t * (F t - P t) ^ 2 ∂ν
    (selfFEValue d + 0.011) * b ^ 2 + 0.65 * v ^ 2 + (-0.26 + 45.53 / 7 - 7.1) * b * v ≤
      (∫ t, selfFEForm c t (D t) (F t) ∂ν) -
      (-90.7 * m ^ 2 + 7.1 * m * b - 3.36 * b ^ 2) +
      d * (∫ t, g t ^ 2 / s t ∂ν) - 36 * Δ -
      (∫ t, (4.2 + 10 * s t) * f t ^ 2 ∂ν) := by
  intro ν s m b v f g P Δ
  have hf : ContinuousOn f (Icc (-1) 1) := by unfold f; fun_prop
  have hs : Continuous s := continuous_const.sub (continuous_id.pow 2)
  have h₁ : Integrable (fun t => f t ^ 2) ν := self_pair_integrable a ha (hf.pow 2)
  have h₂ : Integrable (fun t => s t * f t ^ 2) ν :=
    self_pair_integrable a ha (hs.continuousOn.mul (hf.pow 2))
  have h : (∫ t, (4.2 + 10 * s t) * f t ^ 2 ∂ν) =
      4.2 * (∫ t, f t ^ 2 ∂ν) + 10 * (∫ t, s t * f t ^ 2 ∂ν) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (h₁.const_mul _) (h₂.const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by dsimp only; ring)
  rw [h]
  refine (self_fe_applied a ha hF hD he hd hp).trans ?_
  exact sub_le_sub (sub_le_sub (add_le_add
    (sub_le_sub (self_fe_form a ha hF hD hc) le_rfl) le_rfl) le_rfl) le_rfl

end HarmonicMap
