module

public import HarmonicMap.SixSphere.SelfOCFiveFormHeight
import Mathlib.Tactic.FunProp

/-!
# The trace correction for the odd angular mean

III.5E.2 of `main.tex`, (OC5)–(OC6). Each of the two constant trace
coefficients pairs with the vanishing first moment of the mean.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The height correction is integrable and contributes zero to the pairing. -/
theorem self_oc_five_correction (a : 𝔼) (ha : ‖a‖ = 1)
    {F : ℝ → 𝔽} (hf : ContinuousOn F (Icc (-1) 1)) (b v : 𝔽) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Z := fun t => t * selfOCFiveForm b (F t) 0 0 (487 * c) +
      t * selfOCFiveForm v (F t) 0 0 (-1155 * c)
    (∫ t, t • F t ∂ν) = 0 → Integrable Z ν ∧ (∫ t, Z t ∂ν) = 0 := by
  intro ν Z h
  have hi (w : 𝔽) (H : ℝ) :
      Integrable (fun t => t * selfOCFiveForm w (F t) 0 0 H) ν := by
    apply self_pair_integrable a ha
    suffices ContinuousOn (fun t => t * (-H / 6 * ⟪w, F t⟫)) (Icc (-1) 1) by
      simpa [selfOCFiveForm] using this
    exact continuousOn_id.mul (continuousOn_const.mul
      ((continuousOn_const (c := w)).inner (𝕜 := ℝ) hf))
  have hb := hi b (487 * c)
  have hv := hi v (-1155 * c)
  refine ⟨hb.add hv, ?_⟩
  unfold Z
  rw [integral_add hb hv, self_oc_five_form_height a ha hf b 0 0 (487 * c) h,
    self_oc_five_form_height a ha hf v 0 0 (-1155 * c) h, add_zero]

end HarmonicMap
