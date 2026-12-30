module

public import HarmonicMap.SixSphere.SelfWHSixMain
public import HarmonicMap.SixSphere.SelfWHSixTail
import Mathlib.Tactic.Ring

/-!
# Combining the two source estimates

III.4F.2 of `main.tex`. The low and residual profiles are paired with their
own scalar components before taking absolute values in (WH6).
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

/-- Estimate a source by the two entries in the norm tables of III.4F.2. -/
theorem self_wh_six_pair (a : 𝔼) (ha : ‖a‖ = 1) {f g h : ℝ → ℝ} {V : ℝ → 𝓗}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (hh : ContinuousOn h (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (w v : 𝓗) (b c : ℝ) {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := ∫ t, g t * f t ∂ν
    let q := ∫ t, h t * f t ∂ν
    let U := fun t => h t • v
    let R := fun t => V t - U t
    b ^ 2 * (∫ t, g t ^ 2 ∂ν) = b →
    c * (∫ t, h t ^ 2 ∂ν) = 1 →
    (∫ t, g t * h t ∂ν) = 0 →
    (∫ t, g t * ⟪R t, w⟫ ∂ν) = 0 →
    (∫ t, h t * ⟪R t, w⟫ ∂ν) = 0 →
    c * q ^ 2 ≤ l ^ 2 →
    (∫ t, f t ^ 2 ∂ν) - b * p ^ 2 - c * q ^ 2 ≤ d ^ 2 →
    |∫ t, f t * ⟪V t, w⟫ ∂ν| ≤
      (l * Real.sqrt (∫ t, ‖U t‖ ^ 2 ∂ν) + d * Real.sqrt (∫ t, ‖R t‖ ^ 2 ∂ν)) * ‖w‖ := by
  intro ν p q U R hb hc ho h₁ h₂ hq hs
  have hu : ContinuousOn U (Icc (-1) 1) := hh.smul continuousOn_const
  have hr : ContinuousOn R (Icc (-1) 1) := hv.sub hu
  have hmain := self_wh_six_main (f := f) a ha hh w v c hl hc hq
  have he : c ^ 2 * (∫ t, h t ^ 2 ∂ν) = c := by rw [sq, mul_assoc, hc, mul_one]
  have htail := self_wh_six_tail a ha hf hg hh hr w b c hd hb he ho h₁ h₂ hs
  have iu : Integrable (fun t => f t * ⟪U t, w⟫) ν :=
    self_pair_integrable a ha (hf.mul (hu.inner (𝕜 := ℝ) continuousOn_const))
  have ir : Integrable (fun t => f t * ⟪R t, w⟫) ν :=
    self_pair_integrable a ha (hf.mul (hr.inner (𝕜 := ℝ) continuousOn_const))
  have h (t) : f t * ⟪V t, w⟫ = f t * ⟪U t, w⟫ + f t * ⟪R t, w⟫ := by
    unfold R
    rw [inner_sub_left]
    ring
  simp_rw [h]
  rw [integral_add iu ir, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hmain htail)

end HarmonicMap
