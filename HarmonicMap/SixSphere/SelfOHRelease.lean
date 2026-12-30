module

public import HarmonicMap.Defs.SelfOH
public import HarmonicMap.Defs.SelfWRWeight
public import HarmonicMap.SixSphere.SelfGapOddHeight
import HarmonicMap.SixSphere.SelfGapQuotient
import HarmonicMap.SixSphere.SelfGapProjection
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfWRFourSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The trace contribution before the angular increment

III.5E.3 of `main.tex`, (OH) at zero increment. The second identity
of (Ax) shifts the derivative. The linear height projection then
accounts for the coefficient in (4B.1).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem oh_release_point (p t r f D R K c : ℝ) (hr : r ≤ 1)
    (hs : r ^ 2 = 1 - t ^ 2) :
    let s := 1 - t ^ 2
    let B := selfWRBc + 1.14 * s
    let L := B * D ^ 2 - ((8 * selfWRBc * s + 10 * 1.14 * s ^ 2) * f ^ 2 + B * K ^ 2)
    let P := (6.3536 + 1.14 * s) * K ^ 2 + (selfOHW r - 1) * f ^ 2 -
      24.5 * R ^ 2 - 2.26 * c ^ 2 * t ^ 2
    let A := B * D ^ 2 - (r * (39.6812 - 9.8865 * t ^ 2) + 8.76 * p ^ 2 * r) * f ^ 2
    let W := (7.90 * p ^ 2 - 1.6 * t ^ 2) * f ^ 2 - 24.5 * R ^ 2
    P + L + 2.26 * c ^ 2 * t ^ 2 ≤ A + W - (1 - 0.86 * p ^ 2) * f ^ 2 := by
  intro s B L P A W
  have hb : 6.3536 ≤ selfWRBc := by norm_num [selfWRBc]
  have hb' : 50.82 ≤ 8 * selfWRBc := by linarith only [hb]
  unfold P L A W B s selfOHW
  rw [show t ^ 2 = 1 - r ^ 2 by linarith only [hs]]
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg K),
    mul_le_mul_of_nonneg_right hb' (show 0 ≤ r ^ 2 * f ^ 2 by positivity),
    mul_le_mul_of_nonneg_right hr (show 0 ≤ p ^ 2 * f ^ 2 by positivity)]

private theorem oh_release_linear (p l c S : ℝ) (hl : l ≤ 0.10) (hc : c ^ 2 / 7 ≤ S) :
    (0.32 + 0.65 * l) * c ^ 2 ≤ 2.26 * c ^ 2 * (1 / 7) +
      (8.88 * (0.05 + 0.19 * p ^ 2) - 0.86 * p ^ 2) * S := by
  have h := self_wr_four_linear p l hl
  have hk : 0 ≤ 8.88 * (0.05 + 0.19 * p ^ 2) - 0.86 * p ^ 2 := by
    linarith only [sq_nonneg p]
  linarith only [mul_le_mul_of_nonneg_right (le_trans h.1 h.2.le) (sq_nonneg c),
    mul_le_mul_of_nonneg_left hc hk]

private theorem oh_release_collect {ν : Measure ℝ} {P A W L f : ℝ → ℝ} (p l c : ℝ)
    (hl : l ≤ 0.10) (ip : Integrable P ν) (ia : Integrable A ν) (iw : Integrable W ν)
    (il : Integrable L ν) (el : (∫ t, L t ∂ν) = 0)
    (i₂ : Integrable (fun t => f t ^ 2) ν) (it : Integrable (fun t => t ^ 2) ν)
    (ir : Integrable (fun t => t * (f t - c * t)) ν)
    (ht : (∫ t, t ^ 2 ∂ν) = 1 / 7) (hr : (∫ t, t * (f t - c * t) ∂ν) = 0)
    (h : ∀ᵐ t ∂ν, P t + L t + 2.26 * c ^ 2 * t ^ 2 ≤
      A t + W t - (1 - 0.86 * p ^ 2) * f t ^ 2) :
    (∫ t, P t ∂ν) ≤ (∫ t, A t ∂ν) + (∫ t, W t ∂ν) - (0.32 + 0.65 * l) * c ^ 2 +
      (8.88 * (0.05 + 0.19 * p ^ 2) - 1) * (∫ t, f t ^ 2 ∂ν) := by
  have hc : (∫ t, c ^ 2 * t ^ 2 + 2 * c * (t * (f t - c * t)) ∂ν) ≤
      ∫ t, f t ^ 2 ∂ν := by
    refine integral_mono ((it.const_mul _).add (ir.const_mul _)) i₂ ?_
    intro t
    dsimp only
    linarith only [sq_nonneg (f t - c * t)]
  rw [integral_add (it.const_mul _) (ir.const_mul _), integral_const_mul, integral_const_mul,
    ht, hr] at hc
  have hlin := oh_release_linear p l c (∫ t, f t ^ 2 ∂ν) hl (by linarith only [hc])
  have i₁ : Integrable (fun t => P t + L t) ν := ip.add il
  have i₃ : Integrable (fun t => A t + W t) ν := ia.add iw
  have hle : (∫ t, P t + L t + 2.26 * c ^ 2 * t ^ 2 ∂ν) ≤
      ∫ t, A t + W t - (1 - 0.86 * p ^ 2) * f t ^ 2 ∂ν :=
    integral_mono_ae (i₁.add (it.const_mul _)) (i₃.sub (i₂.const_mul _)) h
  rw [integral_add i₁ (it.const_mul _), integral_add ip il, integral_sub i₃ (i₂.const_mul _),
    integral_add ia iw, integral_const_mul, integral_const_mul, ht, el] at hle
  linarith only [hle, hlin]

/-- The trace terms of (AK1) and (WR4) cover the zero-increment part of (OH). -/
theorem self_oh_release (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    (p l : ℝ) (hl : l ≤ 0.10) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let c := 7 * (∫ t, t * f t ∂ν)
    let R := fun t => f t - c * t
    let K := fun t => D t - s t * dslope f 0 t
    let r := fun t => Real.sqrt (s t)
    let B := fun t => selfWRBc + 1.14 * s t
    let δ := 0.05 + 0.19 * p ^ 2
    let A := fun t => B t * D t ^ 2 -
      (r t * (39.6812 - 9.8865 * t ^ 2) + 8.76 * p ^ 2 * r t) * f t ^ 2
    let W := fun t => (7.90 * p ^ 2 - 1.6 * t ^ 2) * f t ^ 2 - 24.5 * R t ^ 2
    let P₀ := fun t => (6.3536 + 1.14 * s t) * K t ^ 2 +
      (selfOHW (r t) - 1) * f t ^ 2 - 24.5 * R t ^ 2 - 2.26 * c ^ 2 * t ^ 2
    Integrable P₀ ν ∧ Integrable A ν ∧ Integrable W ν ∧
      (∫ t, P₀ t ∂ν) ≤ (∫ t, A t ∂ν) + (∫ t, W t ∂ν) - (0.32 + 0.65 * l) * c ^ 2 +
        (8.88 * δ - 1) * (∫ t, f t ^ 2 ∂ν) := by
  intro ν s c R K r B δ A W P₀
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cr : ContinuousOn r (Icc (-1) 1) := cs.sqrt
  have cB : ContinuousOn B (Icc (-1) 1) := continuousOn_const.add (continuousOn_const.mul cs)
  have cR : ContinuousOn R (Icc (-1) 1) := hf.sub (continuousOn_const.mul continuousOn_id)
  have cK : ContinuousOn K (Icc (-1) 1) := hD.sub (cs.mul (self_gap_quotient hf hD he hd).1)
  have ip : Integrable P₀ ν := self_pair_integrable a ha (by unfold P₀ selfOHW; fun_prop)
  have ia : Integrable A ν := self_pair_integrable a ha (by unfold A; fun_prop)
  have iw : Integrable W ν := self_pair_integrable a ha (by unfold W; fun_prop)
  let U := fun t => B t * D t ^ 2
  let V := fun t => (8 * selfWRBc * s t + 10 * 1.14 * s t ^ 2) * f t ^ 2
  let X := fun t => B t * K t ^ 2
  let L := fun t => U t - (V t + X t)
  have iu : Integrable U ν := self_pair_integrable a ha (cB.mul (hD.pow 2))
  have iv : Integrable V ν := self_pair_integrable a ha (by unfold V; fun_prop)
  have ix : Integrable X ν := self_pair_integrable a ha (cB.mul (cK.pow 2))
  have il : Integrable L ν := iu.sub (iv.add ix)
  have el : (∫ t, L t ∂ν) = 0 := by
    have h : (∫ t, U t ∂ν) = (∫ t, V t ∂ν) + ∫ t, X t ∂ν :=
      (self_gap_odd_height a ha hf hD he hd selfWRBc).2
    unfold L
    have ivx : Integrable (fun t => V t + X t) ν := iv.add ix
    rw [integral_sub iu ivx, integral_add iv ix, h, sub_self]
  obtain ⟨-, -, ht, -, hr⟩ := self_gap_projection a ha hf
  refine ⟨ip, ia, iw, oh_release_collect (f := f) p l c hl ip ia iw il el
    (self_pair_integrable a ha (hf.pow 2)) (self_pair_integrable a ha (continuousOn_id.pow 2))
    (self_pair_integrable a ha (continuousOn_id.mul cR)) ht hr ?_⟩
  filter_upwards [(self_angular_poles a ha).1] with t hs
  have hrs : r t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt hs.le
  have hr' : r t ≤ 1 := by nlinarith only [hrs, sq_nonneg t]
  exact oh_release_point p t (r t) (f t) (D t) (R t) (K t) c hr' hrs

end HarmonicMap
