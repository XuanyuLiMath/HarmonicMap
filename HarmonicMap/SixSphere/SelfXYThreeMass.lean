module

public import HarmonicMap.SixSphere.SelfWRSixEval
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mass of the weak angular average

III.4C.4, `main.tex` immediately after (XY3a). Reflection separates
the two radial parities. Within each parity the residual is orthogonal
to its low polynomial, whose mass follows from the height moments.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem xy_three_remove (a : 𝔼) (ha : ‖a‖ = 1) {g P : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (hp : ContinuousOn P (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t => g t - P t
    (∫ t, P t * r t ∂ν) = 0 →
    (∫ t, g t ^ 2 ∂ν) = (∫ t, P t ^ 2 ∂ν) + ∫ t, r t ^ 2 ∂ν := by
  intro ν r h
  have hr : ContinuousOn r (Icc (-1) 1) := hg.sub hp
  have ip : Integrable (fun t => P t ^ 2) ν := self_pair_integrable a ha (hp.pow 2)
  have ir : Integrable (fun t => r t ^ 2) ν := self_pair_integrable a ha (hr.pow 2)
  rw [← integral_add ip ir]
  refine (self_pair_transfer (G := fun t => g t ^ 2) (F := fun t => P t ^ 2 + r t ^ 2)
    (V := fun t => P t * r t) (ip.add ir) (self_pair_integrable a ha (hp.mul hr)) h
    (ae_of_all _ fun t => ?_)).2
  unfold r
  ring

private theorem xy_three_even (a : 𝔼) (ha : ‖a‖ = 1) (b v : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, selfWRSixF b (10 * v) (t ^ 2) ^ 2 ∂ν) =
      0.2275 * b ^ 2 - 0.4 * b * v + v ^ 2 := by
  intro ν
  let A := v - 0.575 * b
  let B := 21 / 8 * b
  calc
    _ = ∫ t, A ^ 2 * (t ^ 2) ^ 0 + (2 * A * B) * (t ^ 2) ^ 1 + B ^ 2 * (t ^ 2) ^ 2 +
        0 * (t ^ 2) ^ 3 + 0 * (t ^ 2) ^ 4 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [A, B, selfWRSixF]
      ring
    _ = _ := by
      rw [self_wr_six_eval_4 a ha (A ^ 2) (2 * A * B) (B ^ 2) 0 0]
      unfold A B
      ring

/-- The four orthogonal masses charged to the weak angular average in (XY3a). -/
theorem self_xy_three_mass (a : 𝔼) (ha : ‖a‖ = 1) {y : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (-1) 1)) (b v α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let f := fun t => (y t + y (-t)) / 2
    let O := fun t => (y t - y (-t)) / 2
    let η := fun t => f t - selfWRSixF b (10 * v) (t ^ 2)
    let e := fun t => O t - α * t
    (∫ t, η t ∂ν) = 0 → (∫ t, (t ^ 2 - 1 / 7) * η t ∂ν) = 0 →
    (∫ t, t * e t ∂ν) = 0 →
    (∫ t, y t ^ 2 ∂ν) = 0.2275 * b ^ 2 - 0.4 * b * v + v ^ 2 +
      (∫ t, η t ^ 2 ∂ν) + α ^ 2 / 7 + ∫ t, e t ^ 2 ∂ν := by
  intro ν f O η e hm hq he
  have hyr : ContinuousOn (fun t => y (-t)) (Icc (-1) 1) :=
    hy.comp continuousOn_id.neg fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have hf : ContinuousOn f (Icc (-1) 1) := (hy.add hyr).div_const 2
  have ho : ContinuousOn O (Icc (-1) 1) := (hy.sub hyr).div_const 2
  have hs : (∫ t, y t ^ 2 ∂ν) = (∫ t, f t ^ 2 ∂ν) + ∫ t, O t ^ 2 ∂ν := by
    have hν : MeasurePreserving (fun t : ℝ => -t) ν ν := self_angular_reflect a
    have hi : Integrable (fun t => y t ^ 2) ν := self_pair_integrable a ha (hy.pow 2)
    have hir : Integrable (fun t => y (-t) ^ 2) ν := hν.integrable_comp_of_integrable hi
    have hr : (∫ t, y (-t) ^ 2 ∂ν) = ∫ t, y t ^ 2 ∂ν :=
      hν.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t => y t ^ 2)
    have i₁ : Integrable (fun t => f t ^ 2) ν := self_pair_integrable a ha (hf.pow 2)
    have i₂ : Integrable (fun t => O t ^ 2) ν := self_pair_integrable a ha (ho.pow 2)
    rw [← integral_add i₁ i₂]
    refine (self_pair_mean (H := fun t => f t ^ 2 + O t ^ 2)
      hi hir rfl hr (ae_of_all _ fun t => ?_)).2.symm
    unfold f O
    ring
  let F := fun t : ℝ => selfWRSixF b (10 * v) (t ^ 2)
  have cF : ContinuousOn F (Icc (-1) 1) := by unfold F selfWRSixF; fun_prop
  have cη : ContinuousOn η (Icc (-1) 1) := hf.sub cF
  have hz : (∫ t, F t * η t ∂ν) = 0 := by
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    have iq : Integrable (fun t => q t * η t) ν :=
      self_pair_integrable a ha (by unfold q; fun_prop)
    have hd (t : ℝ) : F t * η t =
        (v - 0.2 * b) * η t + (21 / 8 * b) * (q t * η t) := by
      unfold F selfWRSixF q
      ring
    simp_rw [hd]
    rw [integral_add ((self_pair_integrable a ha cη).const_mul _) (iq.const_mul _),
      integral_const_mul, integral_const_mul, hm]
    unfold q
    rw [hq, mul_zero, mul_zero, add_zero]
  have hz' : (∫ t, α * t * e t ∂ν) = 0 := by
    simp_rw [mul_assoc α, integral_const_mul, he, mul_zero]
  have hl : (∫ t, (α * t) ^ 2 ∂ν) = α ^ 2 / 7 := by
    have ht : (∫ t, t ^ 2 ∂ν) = 1 / 7 := by
      simpa only [pow_one] using (self_even_moments a ha 1).2.1.trans
        (show _ = (1 : ℝ) / 7 by norm_num)
    simp_rw [mul_pow, integral_const_mul, ht]
    ring
  have h₁ : (∫ t, f t ^ 2 ∂ν) = (∫ t, F t ^ 2 ∂ν) + ∫ t, η t ^ 2 ∂ν :=
    xy_three_remove a ha hf cF hz
  have h₂ : (∫ t, O t ^ 2 ∂ν) = (∫ t, (α * t) ^ 2 ∂ν) + ∫ t, e t ^ 2 ∂ν :=
    xy_three_remove a ha ho (continuousOn_const.mul continuousOn_id) hz'
  rw [hs, h₁, h₂, hl, add_assoc _ (α ^ 2 / 7)]
  unfold F
  rw [xy_three_even a ha b v]

end HarmonicMap
