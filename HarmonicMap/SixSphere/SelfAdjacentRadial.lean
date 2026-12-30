module

public import HarmonicMap.SixSphere.SelfSignedLaw
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial integration by parts for adjacent angular degrees

III.2B.3, `main.tex` lines 11124–11151. The height density and the
radial derivative together contribute three powers of the squared
radius, so the boundary term vanishes at both poles.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The radial divergence identity for a weight affine in squared height.
The profile and its radial derivative need only extend continuously to the poles. -/
theorem self_adjacent_radial (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) (l m : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let w := fun t : ℝ => l + m * t ^ 2
    let I := fun t => t * w t * D t +
      ((1 - 7 * t ^ 2) * w t + 2 * t ^ 2 * (1 - t ^ 2) * m) * f t
    Integrable I ν ∧ (∫ t, I t ∂ν) = 0 := by
  intro ν w I
  let F := fun t : ℝ => (1 - t ^ 2) ^ 3 * t * w t * f t
  have hw : Continuous w := continuous_const.add (continuous_const.mul (continuous_id.pow 2))
  have hs : Continuous fun t : ℝ => 1 - t ^ 2 := continuous_const.sub (continuous_id.pow 2)
  have hF : ContinuousOn F (Icc (-1) 1) :=
    (((hs.pow 3).mul continuous_id).mul hw).continuousOn.mul hf
  have hA : Continuous fun t : ℝ => (1 - 7 * t ^ 2) * w t + 2 * t ^ 2 * (1 - t ^ 2) * m :=
    ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).mul hw).add
      (((continuous_const.mul (continuous_id.pow 2)).mul hs).mul continuous_const)
  have hc : ContinuousOn I (Icc (-1) 1) :=
    ((continuous_id.mul hw).continuousOn.mul hD).add (hA.continuousOn.mul hf)
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hi : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ 2 * I t) volume (-1) 1 :=
    ((hs.pow 2).continuousOn.mul hc).intervalIntegrable_of_Icc hab
  unfold ν
  rw [self_signed_law a ha]
  constructor
  · have hρ : Continuous fun t : ℝ => (15 / 16 : ℝ) * (1 - t ^ 2) ^ 2 :=
      continuous_const.mul (hs.pow 2)
    rw [integrable_withDensity_iff_integrable_smul' hρ.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hi' : Integrable (fun t : ℝ => (1 - t ^ 2) ^ 2 * I t)
        (volume.restrict (Ioc (-1 : ℝ) 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi
    refine (hi'.const_mul (15 / 16 : ℝ)).congr (Filter.Eventually.of_forall fun t => ?_)
    change 15 / 16 * ((1 - t ^ 2) ^ 2 * I t) =
      (ENNReal.ofReal (15 / 16 * (1 - t ^ 2) ^ 2)).toReal * I t
    rw [ENNReal.toReal_ofReal (by positivity), mul_assoc]
  · have hF' (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
        HasDerivAt F ((1 - t ^ 2) ^ 2 * I t) t := by
      have hp : 0 < 1 - t ^ 2 := by
        linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
      have ds := ((hasDerivAt_pow 2 t).const_sub 1).pow 3
      have dw : HasDerivAt w (2 * t * m) t := by
        refine ((hasDerivAt_const t l).add ((hasDerivAt_pow 2 t).const_mul m)).congr_deriv ?_
        norm_num
        ring
      refine (((ds.mul (hasDerivAt_id' t)).mul dw).mul (hd t ht)).congr_deriv ?_
      unfold I
      norm_num
      field_simp
      ring
    rw [self_signed_density, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hF' hi]
    norm_num [F]

end HarmonicMap
