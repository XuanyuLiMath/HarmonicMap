module

public import HarmonicMap.SixSphere.SelfOHMoments
public import HarmonicMap.SixSphere.SelfGapProjection
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Height cost in the trace comparison

III.5E.3 of `main.tex`. The two moment bounds interpolate to
the entire interval of parameters and the price stops growing at three.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem oh_average {g w y z t : ℝ} (hg : 0 ≤ g) (hw : 9.30 < 7 * w)
    (hy : 7 * y < 77) (hz : 7 * z < 4.58) (ht : 7 * t < 9.59) :
    let h := min g 3
    let q := 0.018 + 0.013 * h
    0 ≤ w - 3.26 * (1 / 7) + 2.68 * g * (1 / 7) - q * y -
      ((1 - h / 3) * z + h / 3 * t) := by
  intro h q
  have hh : 0 ≤ h := le_min hg (by norm_num)
  have hh' : h ≤ 3 := min_le_right _ _
  have hq : 0 ≤ q := by unfold q; positivity
  have h₀ := mul_le_mul_of_nonneg_left hy.le hq
  have h₁ := mul_le_mul_of_nonneg_left hz.le (show 0 ≤ 1 - h / 3 by linarith only [hh'])
  have h₂ := mul_le_mul_of_nonneg_left ht.le (show 0 ≤ h / 3 by positivity)
  unfold q at h₀ ⊢
  linarith only [hw, h₀, h₁, h₂, hh, hh', show h ≤ g from min_le_left _ _]

/-- The price on the linear mode of the trace, integrated against the height law. -/
theorem self_oh_height (a : 𝔼) (ha : ‖a‖ = 1) {g : ℝ} (hg : 0 ≤ g) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let h := min g 3
    let q := 0.018 + 0.013 * h
    let L := fun t => (1 - h / 3) * selfOHZero (r t) + h / 3 * selfOHThree (r t)
    let Y := fun t => (selfOHB (r t) - 487) ^ 2 / 720 + (selfOHV (r t) + 1155) ^ 2 / 10080
    let H := fun t => t ^ 2 * (selfOHW (r t) - 3.26 + 2.68 * g - q * Y t - L t)
    Integrable H ν ∧ 0 ≤ ∫ t, H t ∂ν := by
  intro ν r h q L Y H
  obtain ⟨hw, hy, hz, ht⟩ := self_oh_moments a ha
  have hx : (∫ t, t ^ 2 ∂ν) = 1 / 7 :=
    (self_gap_projection a ha (f := fun _ => 0) continuousOn_const).2.2.1
  let X := fun t : ℝ => t ^ 2
  let W := fun t => X t * selfOHW (r t)
  let Z := fun t => X t * selfOHZero (r t)
  let T := fun t => X t * selfOHThree (r t)
  let V := fun t => X t * Y t
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have ix : Integrable X ν := self_pair_integrable a ha (continuousOn_id.pow 2)
  have iw : Integrable W ν := self_pair_integrable a ha (by unfold W X selfOHW; fun_prop)
  have iz : Integrable Z ν := self_pair_integrable a ha (by unfold Z X selfOHZero; fun_prop)
  have it : Integrable T ν := self_pair_integrable a ha (by unfold T X selfOHThree; fun_prop)
  have iv : Integrable V ν :=
    self_pair_integrable a ha (by unfold V X Y selfOHB selfOHV; fun_prop)
  have i₁ : Integrable (fun t => W t - 3.26 * X t) ν := iw.sub (ix.const_mul _)
  have i₂ : Integrable (fun t => W t - 3.26 * X t + 2.68 * g * X t) ν :=
    i₁.add (ix.const_mul _)
  have i₃ : Integrable (fun t => W t - 3.26 * X t + 2.68 * g * X t - q * V t) ν :=
    i₂.sub (iv.const_mul _)
  have i₄ : Integrable (fun t => (1 - h / 3) * Z t + h / 3 * T t) ν :=
    (iz.const_mul _).add (it.const_mul _)
  have eH : H = fun t => W t - 3.26 * X t + 2.68 * g * X t - q * V t -
      ((1 - h / 3) * Z t + h / 3 * T t) := by
    funext t
    unfold H W L V Z T X
    ring
  rw [eH]
  refine ⟨i₃.sub i₄, ?_⟩
  rw [integral_sub i₃ i₄, integral_sub i₂ (iv.const_mul _), integral_add i₁ (ix.const_mul _),
    integral_sub iw (ix.const_mul _), integral_add (iz.const_mul _) (it.const_mul _)]
  simp only [integral_const_mul, show (∫ t, X t ∂ν) = 1 / 7 from hx]
  exact oh_average hg hw hy hz ht

end HarmonicMap
