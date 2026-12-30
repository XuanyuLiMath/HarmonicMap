module

public import HarmonicMap.Defs.SelfWRDensity
public import HarmonicMap.SixSphere.SelfZonalIBP
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The mixed term of the odd radial average

III.4A.3, `main.tex` lines 13818–13837. Integration by parts moves the
derivative onto the flux. Orthogonality to height then permits the
constant shift by 54 in (WR).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wr_flux_deriv (t : ℝ) :
    HasDerivAt selfWRFlux (-2 * t * (selfWRBc + 2.28 * (1 - t ^ 2))) t := by
  have hs := (hasDerivAt_pow 2 t).const_sub 1
  refine (((hs.const_mul selfWRBc).add ((hs.pow 2).const_mul 1.14)).add_const
    selfWRSigma).congr_deriv ?_
  norm_num
  ring

/-- On profiles perpendicular to height the mixed integral pairs with the shifted weight. -/
theorem self_wr_flux (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, t * f t ∂ν) = 0 →
      (∫ t, selfWRFlux t * D t + t * (-89.74 + 42.45 * t ^ 2 - r t * selfWRU (t ^ 2)) *
        f t ∂ν) = ∫ t, t * (selfWRW (r t) + 54) * f t ∂ν := by
  intro ν r hz
  let B := fun t : ℝ => -2 * t * (selfWRBc + 2.28 * (1 - t ^ 2))
  let F := fun t => selfWRFlux t * f t
  let G := fun t => (1 - t ^ 2) * B t * f t + selfWRFlux t * D t
  let H := fun t => G t - 6 * t * F t
  let V := fun t : ℝ => t * (-89.74 + 42.45 * t ^ 2 - r t * selfWRU (t ^ 2))
  let L := fun t => selfWRFlux t * D t + V t * f t
  have cs : Continuous fun t : ℝ => 1 - t ^ 2 := continuous_const.sub (continuous_id.pow 2)
  have cb : Continuous B := (continuous_const.mul continuous_id).mul
    (continuous_const.add (continuous_const.mul cs))
  have cφ : Continuous selfWRFlux := continuous_iff_continuousAt.mpr
    fun t => (wr_flux_deriv t).continuousAt
  have cf : ContinuousOn F (Icc (-1) 1) := cφ.continuousOn.mul hf
  have cg : ContinuousOn G (Icc (-1) 1) :=
    ((cs.mul cb).continuousOn.mul hf).add (cφ.continuousOn.mul hD)
  have hfg (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt F (G t / (1 - t ^ 2)) t := by
    have hs : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    refine ((wr_flux_deriv t).mul (hd t ht)).congr_deriv ?_
    unfold G B
    field_simp
  have hzero : (∫ t, H t ∂ν) = 0 := self_zonal_ibp a ha cf cg hfg
  have cv : Continuous V := continuous_id.mul
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sub
      (cs.sqrt.mul (continuous_const.add (continuous_const.mul (continuous_id.pow 2)))))
  have il : Integrable L ν := self_pair_integrable a ha
    ((cφ.continuousOn.mul hD).add (cv.continuousOn.mul hf))
  have ih : Integrable H ν := self_pair_integrable a ha
    (cg.sub ((continuousOn_const.mul continuousOn_id).mul cf))
  have iz : Integrable (fun t => 54 * (t * f t)) ν :=
    (self_pair_integrable a ha (f := fun t => t * f t) (continuousOn_id.mul hf)).const_mul _
  calc
    (∫ t, L t ∂ν) = (∫ t, L t ∂ν) - (∫ t, H t ∂ν) + 54 * (∫ t, t * f t ∂ν) := by
      rw [hzero, hz, mul_zero, sub_zero, add_zero]
    _ = _ := by
      have isub : Integrable (fun t => L t - H t) ν := il.sub ih
      rw [← integral_sub il ih, ← integral_const_mul, ← integral_add isub iz]
      apply integral_congr_ae
      filter_upwards [(self_angular_poles a ha).1] with t ht
      dsimp only [L, H, F, G, V, B, r, selfWRFlux, selfWRW]
      rw [Real.sq_sqrt ht.le, sub_sub_cancel]
      ring

end HarmonicMap
