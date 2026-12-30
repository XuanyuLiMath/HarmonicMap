module

public import HarmonicMap.SixSphere.SelfOHCompare
public import HarmonicMap.SixSphere.SelfOHHeight
public import HarmonicMap.SixSphere.SelfOHNull
public import HarmonicMap.SixSphere.SelfOHGap
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Payment for the odd trace row

III.5E.3 of `main.tex`. The two subtracted multiples of height
can be discarded against the odd average. This gives the comparison
before minimizing over the projection in (OC5).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem oh_pay {ν : Measure ℝ} {P G H W T : ℝ → ℝ} {q c : ℝ}
    (ip : Integrable P ν) (ig : Integrable G ν) (ih : Integrable H ν)
    (iw : Integrable W ν) (it : Integrable T ν)
    (hg : 0 ≤ ∫ t, G t ∂ν) (hh : 0 ≤ ∫ t, H t ∂ν) (hw : (∫ t, W t ∂ν) = 0)
    (h : ∀ᵐ t ∂ν, q * P t + G t + c ^ 2 * H t + W t ≤ T t) :
    q * (∫ t, P t ∂ν) ≤ ∫ t, T t ∂ν := by
  have i₁ : Integrable (fun t => q * P t + G t) ν := (ip.const_mul q).add ig
  have i₂ : Integrable (fun t => q * P t + G t + c ^ 2 * H t) ν := i₁.add (ih.const_mul _)
  have i₃ : Integrable (fun t => q * P t + G t + c ^ 2 * H t + W t) ν := i₂.add iw
  refine le_trans ?_ (integral_mono_ae i₃ it h)
  rw [integral_add i₂ iw, integral_add i₁ (ih.const_mul _), integral_add (ip.const_mul _) ig,
    integral_const_mul, integral_const_mul, hw]
  linarith only [hg, mul_nonneg (sq_nonneg c) hh]

/-- Inequality (OH1) for a continuous odd trace and its weighted height derivative. -/
theorem self_oh_one (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    {g : ℝ} (hg : 0 ≤ g) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let c := 7 * (∫ t, t * f t ∂ν)
    let R := fun t => f t - c * t
    let K := fun t => D t - s t * dslope f 0 t
    let r := fun t => Real.sqrt (s t)
    let h := min g 3
    let q := 0.018 + 0.013 * h
    let P := fun t => (selfOHB (r t) * f t - 10 * t * (19 - 6 * r t ^ 2) * K t -
        487 * c * t) ^ 2 / 720 + (selfOHV (r t) * f t - 160 * t * K t + 1155 * c * t) ^ 2 / 10080
    let T := fun t => (6.3536 + 1.14 * s t) * K t ^ 2 + 0.60 * g * (K t ^ 2 / s t) +
      (selfOHW (r t) - 1 + 2.68 * g) * f t ^ 2 - 24.5 * R t ^ 2 - 2.26 * c ^ 2 * t ^ 2
    Integrable P ν ∧ Integrable T ν ∧ q * (∫ t, P t ∂ν) ≤ ∫ t, T t ∂ν := by
  intro ν s c R K r h q P T
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cr : ContinuousOn r (Icc (-1) 1) := cs.sqrt
  have cR : ContinuousOn R (Icc (-1) 1) := hf.sub (continuousOn_const.mul continuousOn_id)
  have cK : ContinuousOn K (Icc (-1) 1) := hD.sub (cs.mul (self_gap_quotient hf hD he hd).1)
  have ip : Integrable P ν := self_pair_integrable a ha (by unfold P selfOHB selfOHV; fun_prop)
  have iK : Integrable (fun t => K t ^ 2 / s t) ν := (self_oh_eighteen a ha hf hD he hd).1
  have it : Integrable T ν := by
    have i₁ : Integrable (fun t => (6.3536 + 1.14 * s t) * K t ^ 2) ν :=
      self_pair_integrable a ha (by fun_prop)
    have i₂ : Integrable (fun t => (selfOHW (r t) - 1 + 2.68 * g) * f t ^ 2) ν :=
      self_pair_integrable a ha (by unfold selfOHW; fun_prop)
    have i₃ : Integrable (fun t => 24.5 * R t ^ 2) ν := self_pair_integrable a ha (by fun_prop)
    have i₄ : Integrable (fun t : ℝ => 2.26 * c ^ 2 * t ^ 2) ν :=
      self_pair_integrable a ha (by fun_prop)
    exact (((i₁.add (iK.const_mul _)).add i₂).sub i₃).sub i₄
  obtain ⟨ig, hg'⟩ := self_oh_gap a ha hf hD he hd hg
  obtain ⟨ih, hh⟩ := self_oh_height a ha hg
  obtain ⟨iw, hw⟩ := self_oh_null a ha hf hD he hd g q (5.3 - 0.6 * h)
  refine ⟨ip, it, oh_pay (c := c) ip ig ih iw it hg' hh hw ?_⟩
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have hrs : r t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht.le
  have hr : r t ≤ 1 := by nlinarith only [hrs, sq_nonneg t]
  exact self_oh_compare hg (Real.sqrt_nonneg _) hr hrs c (f t) (K t)

end HarmonicMap
