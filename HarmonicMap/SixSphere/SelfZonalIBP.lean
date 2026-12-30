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
# Integration by parts for the zonal coefficients

III.2D.3, `main.tex` lines 11662–11776. The derivative in the height
coordinate contributes one power of the squared radius in addition
to the two in the probability density.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- The radial derivative has divergence minus six times height. -/
theorem self_zonal_ibp (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, D t - 6 * t * f t ∂ν) = 0 := by
  intro ν
  let F := fun t : ℝ => (1 - t ^ 2) ^ 3 * f t
  let I := fun t : ℝ => D t - 6 * t * f t
  have hs : Continuous fun t : ℝ => 1 - t ^ 2 := continuous_const.sub (continuous_id.pow 2)
  have hF : ContinuousOn F (Icc (-1) 1) := (hs.pow 3).continuousOn.mul hf
  have hI : ContinuousOn I (Icc (-1) 1) :=
    hD.sub ((continuousOn_const.mul continuousOn_id).mul hf)
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hi : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) ^ 2 * I t) volume (-1) 1 :=
    ((hs.pow 2).continuousOn.mul hI).intervalIntegrable_of_Icc hab
  have hF' (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt F ((1 - t ^ 2) ^ 2 * I t) t := by
    have hp : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    have ds := ((hasDerivAt_pow 2 t).const_sub 1).pow 3
    refine (ds.mul (hd t ht)).congr_deriv ?_
    unfold I
    norm_num
    field_simp
    ring
  change (∫ t, I t ∂ν) = 0
  unfold ν
  rw [self_signed_law a ha, self_signed_density,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF hF' hi]
  norm_num [F]

end HarmonicMap
