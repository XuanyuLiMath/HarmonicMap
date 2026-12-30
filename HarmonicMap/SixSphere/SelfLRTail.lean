module

public import HarmonicMap.SixSphere.SelfLRSquare
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfZonalBasic
import Mathlib.Tactic.Linarith

/-!
# The two separate costs above the fourth mode

III.6B.3 of `main.tex`. The remaining fixed source is
paired only with the reserve r. This step introduces
no mixed term between the two sources.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuity of the residual after retaining the first three even polynomials. -/
theorem self_lr_tail_continuous (ν : Measure ℝ) {f : ℝ → E} (hf : ContinuousOn f (Icc (-1) 1)) :
    ContinuousOn (selfLRTail ν f) (Icc (-1) 1) := by
  have h (i : ℕ) (x : E) : Continuous (fun t => selfZonal i t • x) :=
    (self_zonal_continuous i).smul continuous_const
  exact hf.sub ((continuous_const.add (h 2 _)).add (h 4 _)).continuousOn

/-- Split the high coefficient between the two sources in the remaining radial space. -/
theorem self_lr_tail (a : 𝔼) (ha : ‖a‖ = 1) {u v x : ℝ → E}
    (hu : ContinuousOn u (Icc (-1) 1)) (hv : ContinuousOn v (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1)) {L D r : ℝ} (hl : 0 < L) (hr : 0 < r) (hd : L + r ≤ D) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (-((∫ t, ‖u t‖ ^ 2 ∂ν) / r)) / 4 - L⁻¹ * (∫ t, ‖v t‖ ^ 2 ∂ν) / 4 ≤
      D * (∫ t, ‖x t‖ ^ 2 ∂ν) + (∫ t, ⟪u t, x t⟫ ∂ν) + (∫ t, ⟪v t, x t⟫ ∂ν) := by
  intro ν
  have ix : Integrable (fun t => ‖x t‖ ^ 2) ν := self_pair_integrable a ha (hx.norm.pow 2)
  have h (f : ℝ → E) (hf : ContinuousOn f (Icc (-1) 1)) (d : ℝ) (hd' : 0 < d) :
      -((∫ t, ‖f t‖ ^ 2 ∂ν) / d) / 4 ≤
        d * (∫ t, ‖x t‖ ^ 2 ∂ν) + (∫ t, ⟪f t, x t⟫ ∂ν) := by
    have hi : Integrable (fun t => ‖f t‖ ^ 2) ν := self_pair_integrable a ha (hf.norm.pow 2)
    have hj : Integrable (fun t => ⟪f t, x t⟫) ν :=
      self_pair_integrable a ha (hf.inner (𝕜 := ℝ) hx)
    have hh := integral_mono (((hi.div_const d).neg).div_const 4) ((ix.const_mul d).add hj)
      (fun t => self_lr_young hd' (f t) (x t))
    simpa only [Pi.add_apply, Pi.neg_apply, integral_div, integral_neg, integral_add
      (ix.const_mul d) hj, integral_const_mul] using hh
  have hs := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ ∫ t, ‖x t‖ ^ 2 ∂ν from integral_nonneg fun t => sq_nonneg _)
  rw [← div_eq_inv_mul]
  linarith only [h u hu r hr, h v hv L hl, hs]

end HarmonicMap
