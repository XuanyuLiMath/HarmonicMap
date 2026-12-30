module

public import HarmonicMap.SixSphere.SelfLIData
public import HarmonicMap.SixSphere.SelfLIRows
public import HarmonicMap.SixSphere.SelfLIPrice
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Positivity

/-!
# The high mean paired with the fixed matrix

III.6B.1 and III.6C.2 of `main.tex`. The trace enters with a negative sign.
The affine part contributes zero by orthogonality of the high mean.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Estimate (EV4) before applying the remaining high-mean budget. -/
theorem self_li_four (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → 𝔽}
    (hf : ContinuousOn F (Icc (-1) 1)) (b v : 𝔽) (S : 𝕄) (hs : Sᵀ = S)
    (ht : S.trace = 0) {h : ℝ} (hh : |h| ≤ 0.0203) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let M := Real.sqrt (∫ t, ‖F t‖ ^ 2 ∂ν)
    (∀ z : 𝔽, (∫ t, ⟪z, F t⟫ ∂ν) = 0 ∧ (∫ t, (t ^ 2 - 1 / 7) * ⟪z, F t⟫ ∂ν) = 0) →
      |∫ t, selfLAZeroLow b v (F t) t h S ∂ν| ≤
        M * ((0.54 * p + 0.025) * ‖b‖ + (0.16 * p + 0.13) * ‖v‖) := by
  intro ν p M ho
  let X := fun t => selfLIHB t * ⟪b, F t⟫
  let Y := fun t => selfLIHV t * ⟪v, F t⟫
  let U := fun t => selfLISB t * ⟪toEuclideanLin S b, F t⟫
  let V := fun t => selfLISV t * ⟪toEuclideanLin S v, F t⟫
  obtain ⟨ix, iy, iu, iv, hx, hy, hu, hv⟩ := self_li_data a ha hf b v S hs ht ho
  have he : (fun t => selfLAZeroLow b v (F t) t h S) =ᵐ[ν]
      fun t => -h / 6 * (X t + Y t) + (U t + V t) / Real.sqrt 6 := by
    filter_upwards [(self_angular_poles a ha).1] with t ht'
    exact self_li_rows b v (F t) h S hs t ht'.le
  have i₁ : Integrable (fun t => X t + Y t) ν := ix.add iy
  have i₂ : Integrable (fun t => U t + V t) ν := iu.add iv
  rw [integral_congr_ae he, integral_add (i₁.const_mul _) (i₂.div_const _),
    integral_const_mul, integral_div, integral_add ix iy, integral_add iu iv]
  exact self_li_price hh (by unfold p; positivity) (norm_nonneg b) (norm_nonneg v)
    (Real.sqrt_nonneg _) hx hy hu hv

end HarmonicMap
