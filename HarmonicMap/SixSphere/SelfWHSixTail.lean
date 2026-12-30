module

public import HarmonicMap.SixSphere.SelfWHSixRemove
public import HarmonicMap.SixSphere.SelfWHSixCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The contribution from higher degrees

III.4F.2 of `main.tex`. Pair the residual angular profile only with the
part of the source orthogonal to the two low tests.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

private theorem wh_six_subtract (a : 𝔼) (ha : ‖a‖ = 1) {f g h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hh : ContinuousOn h (Icc (-1) 1)) (u : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, g t * h t ∂ν) = 0 →
    (∫ t, (f t - u * g t) * h t ∂ν) = ∫ t, f t * h t ∂ν := by
  intro ν he
  have i₁ : Integrable (fun t => f t * h t) ν := self_pair_integrable a ha (hf.mul hh)
  have i₂ : Integrable (fun t => g t * h t) ν := self_pair_integrable a ha (hg.mul hh)
  simp_rw [sub_mul, mul_assoc u]
  rw [integral_sub i₁ (i₂.const_mul u), integral_const_mul, he, mul_zero, sub_zero]

/-- Residual pairing after removal of the low moments. -/
theorem self_wh_six_tail (a : 𝔼) (ha : ‖a‖ = 1) {f g h : ℝ → ℝ} {V : ℝ → 𝓗}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hh : ContinuousOn h (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (w : 𝓗) (b c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := ∫ t, g t * f t ∂ν
    let q := ∫ t, h t * f t ∂ν
    b ^ 2 * (∫ t, g t ^ 2 ∂ν) = b →
    c ^ 2 * (∫ t, h t ^ 2 ∂ν) = c →
    (∫ t, g t * h t ∂ν) = 0 →
    (∫ t, g t * ⟪V t, w⟫ ∂ν) = 0 →
    (∫ t, h t * ⟪V t, w⟫ ∂ν) = 0 →
    (∫ t, f t ^ 2 ∂ν) - b * p ^ 2 - c * q ^ 2 ≤ d ^ 2 →
    |∫ t, f t * ⟪V t, w⟫ ∂ν| ≤ d * Real.sqrt (∫ t, ‖V t‖ ^ 2 ∂ν) * ‖w‖ := by
  intro ν p q hb hc ho h₁ h₂ hs
  let F := fun t => f t - b * p * g t
  let G := fun t => F t - c * q * h t
  have cF : ContinuousOn F (Icc (-1) 1) := hf.sub (continuousOn_const.mul hg)
  have cG : ContinuousOn G (Icc (-1) 1) := cF.sub (continuousOn_const.mul hh)
  have hq : (∫ t, h t * F t ∂ν) = q := by
    unfold q
    simp_rw [mul_comm (h _)]
    exact wh_six_subtract a ha hf hg hh (b * p) ho
  have hF : (∫ t, F t ^ 2 ∂ν) = (∫ t, f t ^ 2 ∂ν) - b * p ^ 2 :=
    self_wh_six_remove a ha hf hg b hb
  have hG : (∫ t, G t ^ 2 ∂ν) = (∫ t, F t ^ 2 ∂ν) - c * q ^ 2 := by
    have h := self_wh_six_remove a ha cF hh c hc
    rw [hq] at h
    exact h
  have hW : ContinuousOn (fun t => ⟪V t, w⟫) (Icc (-1) 1) :=
    hv.inner (𝕜 := ℝ) continuousOn_const
  have he : (∫ t, G t * ⟪V t, w⟫ ∂ν) = ∫ t, f t * ⟪V t, w⟫ ∂ν :=
    (wh_six_subtract a ha cF hh hW (c * q) h₂).trans (wh_six_subtract a ha hf hg hW (b * p) h₁)
  rw [← he]
  exact self_wh_six_cauchy a ha cG hv w hd (by rw [hG, hF]; exact hs)

end HarmonicMap
