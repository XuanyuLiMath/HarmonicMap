module

public import HarmonicMap.SixSphere.SelfZonalIBP
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfOCHeight
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Removing the quadratic derivative from the angular mean

III.5C.1 and III.5H.1 of `main.tex`, (SC3). Integration by parts against
height identifies the cross term with the quadratic coefficient.
The identity holds without assuming parity of the profile.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The degree-two term accounts for exactly fourteen times its squared mass. -/
theorem self_hb_even_derivative (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (h : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * F t ∂ν)
    (∫ t, D t ^ 2 / s t ∂ν) - 14 * (3 / 16 * b ^ 2) =
      ∫ t, (D t - 21 / 4 * t * s t * b) ^ 2 / s t ∂ν := by
  intro ν s b
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have iD : Integrable (fun t => t * D t) ν := self_pair_integrable a ha (continuousOn_id.mul hd)
  have hcross : (∫ t, t * D t ∂ν) = b / 2 := by
    let G := fun t => s t * F t + t * D t
    have cg : ContinuousOn G (Icc (-1) 1) := (cs.mul hf).add (continuousOn_id.mul hd)
    have df (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
        HasDerivAt (fun z => z * F z) (G t / (1 - t ^ 2)) t := by
      have hs : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      refine ((hasDerivAt_id' t).mul (h t ht)).congr_deriv ?_
      unfold G s
      field_simp
    have iF : Integrable (fun t => (t ^ 2 - 1 / 7) * F t) ν :=
      self_pair_integrable a ha (((continuousOn_id.pow 2).sub continuousOn_const).mul hf)
    have hz : (∫ t, t * D t ∂ν) - 7 * (∫ t, (t ^ 2 - 1 / 7) * F t ∂ν) = 0 := by
      rw [← integral_const_mul, ← integral_sub iD (iF.const_mul 7)]
      refine Eq.trans ?_ (self_zonal_ibp a ha (continuousOn_id.mul hf) cg df)
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp only [G, s, Pi.mul_apply, id]
      ring
    unfold b
    linarith only [hz]
  have hmoment : (∫ t, t ^ 2 * s t ∂ν) = 2 / 21 := by
    refine Eq.trans ?_ ((self_wr_six_eval_4 a ha 0 1 (-1) 0 0).trans (by norm_num))
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [s]
    ring
  have i₁ : Integrable (fun t => D t ^ 2 / s t) ν := self_oc_inverse a ha (hd.pow 2)
  have i₂ : Integrable (fun t => t ^ 2 * s t) ν :=
    self_pair_integrable a ha ((continuousOn_id.pow 2).mul cs)
  have i₃ : Integrable (fun t => D t ^ 2 / s t - (21 / 2 * b) * (t * D t)) ν :=
    i₁.sub (iD.const_mul _)
  symm
  calc
    _ = ∫ t, D t ^ 2 / s t - (21 / 2 * b) * (t * D t) +
        (21 / 4 * b) ^ 2 * (t ^ 2 * s t) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [(self_angular_poles a ha).1] with t ht
      have hs : 0 < s t := ht
      field_simp
      ring
    _ = _ := by
      rw [integral_add i₃ (i₂.const_mul _), integral_sub i₁ (iD.const_mul _),
        integral_const_mul, integral_const_mul, hcross, hmoment]
      ring

end HarmonicMap
