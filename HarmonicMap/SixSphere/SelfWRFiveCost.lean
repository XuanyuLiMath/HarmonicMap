module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfWRCost
import HarmonicMap.SixSphere.SelfWRSixPoint
import Mathlib.Tactic.Linarith

/-!
# Integrated cost of the even trace pairing

III.4B.1, `main.tex` lines 14157–14181. Complete the square before
integrating and apply the pointwise part of (WR6) to the high
remainder. The weight W is positive on the whole height interval.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wr_five_cost_sum {ν : Measure ℝ} {f g u v w : ℝ → ℝ} {R : ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hu : Integrable u ν)
    (hv : Integrable v ν) (hw : Integrable w ν)
    (he : ∀ᵐ t ∂ν, f t ≤ g t + 2 * u t + (5.33 + 2.17 * R) * v t + 14 * R * w t) :
    (∫ t, f t ∂ν) ≤ (∫ t, g t ∂ν) + 2 * (∫ t, u t ∂ν) +
      (5.33 + 2.17 * R) * (∫ t, v t ∂ν) + 14 * R * (∫ t, w t ∂ν) := by
  have i₂ := hu.const_mul 2
  have i₃ := hv.const_mul (5.33 + 2.17 * R)
  have i₄ := hw.const_mul (14 * R)
  have h₁ := integral_add ((hg.add i₂).add i₃) i₄
  have h₂ := integral_add (hg.add i₂) i₃
  simp only [Pi.add_apply] at h₁ h₂
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add hg i₂, ← h₂, ← h₁]
  exact integral_mono_ae hf (((hg.add i₂).add i₃).add i₄) he

/-- The cost in (WR5) with the low quadratic and the linear pairing left as integrals. -/
theorem self_wr_five_cost (a : 𝔼) (ha : ‖a‖ = 1) (b Y c : ℝ) {η h : ℝ → ℝ}
    (hη : ContinuousOn η (Icc (-1) 1)) (hh : ContinuousOn h (Icc (-1) 1))
    (hR : 0 < selfWRSixR b Y) (hR' : selfWRSixR b Y ≤ 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let r := fun t => Real.sqrt (1 - x t)
    let A := fun t => selfWRSixA b Y (x t)
    let D := fun t => selfWRSixD b Y (x t)
    let F := fun t => selfWRSixF b Y (x t)
    let W := fun t => selfWRSixW (x t)
    let R := selfWRSixR b Y
    let K := fun t => selfWRSixK b Y c (x t)
    (∫ t, D t * (F t + η t) ^ 2 + 2 * r t * h t * (A t * (F t + η t) - c) ∂ν) ≤
      (∫ t, D t * F t ^ 2 + W t * (A t * F t - c) ^ 2 / (14 * R) ∂ν) +
      2 * (∫ t, K t * η t ∂ν) + (5.33 + 2.17 * R) * (∫ t, η t ^ 2 ∂ν) +
      14 * R * (∫ t, (1 - x t) / W t * h t ^ 2 ∂ν) := by
  intro ν x r A D F W R K
  have hw (t : ℝ) (ht : x t ≤ 1) : 0 < W t := by
    unfold W selfWRSixW
    linarith only [ht]
  have cx : ContinuousOn x (Icc (-1) 1) := by unfold x; fun_prop
  have cr : ContinuousOn r (Icc (-1) 1) := (continuousOn_const.sub cx).sqrt
  have ca : ContinuousOn A (Icc (-1) 1) := by unfold A selfWRSixA; fun_prop
  have cd : ContinuousOn D (Icc (-1) 1) := by unfold D selfWRSixD; fun_prop
  have cf : ContinuousOn F (Icc (-1) 1) := by unfold F selfWRSixF; fun_prop
  have cw : ContinuousOn W (Icc (-1) 1) := by unfold W selfWRSixW; fun_prop
  have ck : ContinuousOn K (Icc (-1) 1) :=
    (((cd.add ((cw.mul (ca.pow 2)).div_const (14 * R))).mul cf).sub
      (((cw.mul ca).mul (continuousOn_const (c := c))).div_const (14 * R)))
  have cp : ContinuousOn (fun t => (1 - x t) / W t) (Icc (-1) 1) :=
    (continuousOn_const.sub cx).div cw fun t ht =>
      (hw t ((sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht))).ne'
  refine wr_five_cost_sum (R := R) (self_pair_integrable a ha ?_)
    (self_pair_integrable a ha ?_) (self_pair_integrable a ha (ck.mul hη))
    (self_pair_integrable a ha (hη.pow 2)) (self_pair_integrable a ha (cp.mul (hh.pow 2))) ?_
  · fun_prop
  · exact (cd.mul (cf.pow 2)).add
      ((cw.mul (((ca.mul cf).sub continuousOn_const).pow 2)).div_const (14 * R))
  · filter_upwards [(self_angular_poles a ha).1] with t ht
    have hx : x t ≤ 1 := sub_nonneg.mp ht.le
    have hr : r t ^ 2 = 1 - x t := Real.sq_sqrt ht.le
    have hl := self_wr_six_point b Y (x t) (sq_nonneg t) hx hR hR'
    rw [← mul_assoc 2 (K t), ← mul_assoc (14 * R), ← hr]
    exact (self_wr_cost (D t) (A t) (F t) (η t) (h t) (r t) c R (W t) hR (hw t hx)).trans
      (add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_right hl (sq_nonneg (η t))) _) _)

end HarmonicMap
