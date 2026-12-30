module

public import HarmonicMap.SixSphere.SelfOHAx
public import HarmonicMap.SixSphere.SelfOHEighteen
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distribution of the trace derivative

III.5E.3 of `main.tex`. Each coefficient is nonnegative even
at the larger endpoint of the price in (OH1).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem oh_weight {ν : Measure ℝ} {K R : ℝ → ℝ} {a b : ℝ}
    (ik : Integrable K ν) (ir : Integrable R ν) (hb : 0 ≤ b)
    (h : a * (∫ t, R t ∂ν) ≤ ∫ t, K t ∂ν) :
    let W := fun t => b * (K t - a * R t)
    Integrable W ν ∧ 0 ≤ ∫ t, W t ∂ν := by
  intro W
  refine ⟨(ik.sub (ir.const_mul a)).const_mul b, ?_⟩
  unfold W
  rw [integral_const_mul, integral_sub ik (ir.const_mul a), integral_const_mul]
  exact mul_nonneg hb (sub_nonneg.mpr h)

/-- The three gaps cover the kinetic terms assigned to them in (OH1). -/
theorem self_oh_gap (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    {g : ℝ} (hg : 0 ≤ g) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let c := 7 * (∫ t, t * f t ∂ν)
    let R := fun t => f t - c * t
    let K := fun t => D t - s t * dslope f 0 t
    let q := 0.018 + 0.013 * min g 3
    let G := fun t => (6.3536 - 52.7 * q) * (K t ^ 2 - 8 * R t ^ 2) +
      (1.14 + 52.7 * q) * (s t * K t ^ 2 - 72 / 7 * (s t * R t ^ 2)) +
      0.60 * g * (K t ^ 2 / s t - 18 * R t ^ 2)
    Integrable G ν ∧ 0 ≤ ∫ t, G t ∂ν := by
  intro ν s c R K q G
  have h₀ : 0 ≤ min g 3 := le_min hg (by norm_num)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : 0 ≤ 6.3536 - 52.7 * q := by
    unfold q
    linarith only [show min g 3 ≤ 3 from min_le_right _ _]
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cR : ContinuousOn R (Icc (-1) 1) := hf.sub (continuousOn_const.mul continuousOn_id)
  have cK : ContinuousOn K (Icc (-1) 1) := hD.sub (cs.mul (self_gap_quotient hf hD he hd).1)
  have ir : Integrable (fun t => R t ^ 2) ν := self_pair_integrable a ha (cR.pow 2)
  have ik : Integrable (fun t => K t ^ 2) ν := self_pair_integrable a ha (cK.pow 2)
  obtain ⟨h₁, h₂⟩ := self_oh_ax a ha hf hD he hd
  obtain ⟨ij, h₃⟩ := self_oh_eighteen a ha hf hD he hd
  obtain ⟨i₁, e₁⟩ := oh_weight ik ir hq' h₁
  obtain ⟨i₂, e₂⟩ := oh_weight (self_pair_integrable a ha (cs.mul (cK.pow 2)))
    (self_pair_integrable a ha (cs.mul (cR.pow 2))) (show 0 ≤ 1.14 + 52.7 * q by positivity) h₂
  obtain ⟨i₃, e₃⟩ := oh_weight ij ir (show 0 ≤ 0.60 * g by positivity) h₃
  refine ⟨(i₁.add i₂).add i₃, ?_⟩
  have eq := integral_add (i₁.add i₂) i₃
  simp only [Pi.add_apply] at eq
  rw [integral_add i₁ i₂] at eq
  exact le_trans (add_nonneg (add_nonneg e₁ e₂) e₃) (le_of_eq eq.symm)

end HarmonicMap
