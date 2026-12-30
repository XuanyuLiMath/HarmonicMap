module

public import HarmonicMap.Defs.SixSphere
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import HarmonicMap.Link.Residual
import HarmonicMap.SixSphere.TestGain
import Mathlib.Tactic.Linarith

/-!
# Remainder in the cost of a strong target rotation

III.2B.2, `main.tex` lines 11048–11061. Remove the component along
the unit axis before applying Cauchy–Schwarz in the strong direction.
This gives a joint bound without dividing by the length of that direction.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem jc_remainder_point (b j r : 𝔼) (hb : ‖b‖ = 1)
    (hj : ⟪j, b⟫ = (0 : ℝ)) :
    ⟪r, j⟫ ^ 2 + ‖j‖ ^ 2 * ⟪r, b⟫ ^ 2 ≤ ‖r‖ ^ 2 * ‖j‖ ^ 2 := by
  have hbj : ⟪b, j⟫ = (0 : ℝ) := (real_inner_comm j b).trans hj
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (r - ⟪r, b⟫ • b) j) 2
  rw [sq_abs, mul_pow, norm_sub_sq_real, inner_sub_left, real_inner_smul_left, hbj,
    mul_zero, sub_zero, real_inner_smul_right, norm_smul, hb, mul_one,
    Real.norm_eq_abs, sq_abs] at h
  linarith only [h]

/-- The strong and axial residuals together cost at most the total residual mass. -/
theorem self_jc_remainder {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (b j : 𝔼) (hb : ‖b‖ = 1) (hj : ⟪j, b⟫ = (0 : ℝ)) :
    let y := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let p := fun ξ => (⟪u ξ, j⟫ : ℝ)
    let A := (firstHarmonic u).adjoint
    (31.25 + 0.625) * (∫ ξ : 𝕊, p ξ ^ 2 ∂μ) +
        0.625 * ‖j‖ ^ 2 * (∫ ξ : 𝕊, y ξ ^ 2 ∂μ) ≤
      (31.25 + 0.625) * (‖A j‖ ^ 2 / 7 + (1 - firstHarmonicMass u) * ‖j‖ ^ 2) +
        0.625 * (‖A b‖ ^ 2 / 7) * ‖j‖ ^ 2 := by
  intro y p A
  let r := fun ξ : 𝕊 => u ξ - firstHarmonic u (ξ : 𝔼)
  have cr : Continuous r := (continuous_sphere_restrict hu.contDiffOn.continuousOn).sub
    ((firstHarmonic u).continuous.comp continuous_subtype_val)
  have hi (w : 𝔼) : Integrable (fun ξ : 𝕊 => ⟪r ξ, w⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ ((cr.inner continuous_const).pow 2)
  have hs (w : 𝔼) : (∫ ξ : 𝕊, ⟪u ξ, w⟫ ^ 2 ∂μ) =
      ‖A w‖ ^ 2 / 7 + ∫ ξ : 𝕊, ⟪r ξ, w⟫ ^ 2 ∂μ := by
    rw [(integral_sq_inner_split hu w).1]
    refine congrArg (· + ∫ ξ : 𝕊, ⟪r ξ, w⟫ ^ 2 ∂μ) ?_
    have h := integral_inner_CLM_sq (firstHarmonic u) w
    norm_num only [Nat.cast_ofNat, show (6 : ℝ) + 1 = 7 by norm_num] at h
    refine Eq.trans ?_ h
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [real_inner_comm w])
  have hjoint : (∫ ξ : 𝕊, ⟪r ξ, j⟫ ^ 2 ∂μ) + ‖j‖ ^ 2 * (∫ ξ : 𝕊, ⟪r ξ, b⟫ ^ 2 ∂μ) ≤
      (1 - firstHarmonicMass u) * ‖j‖ ^ 2 := by
    rw [← integral_normSq_residual hu, ← integral_mul_const, ← integral_const_mul,
      ← integral_add (hi j) ((hi b).const_mul _)]
    exact integral_mono ((hi j).add ((hi b).const_mul _))
      (integrable_sphere_of_continuous 6 _ ((cr.norm.pow 2).mul continuous_const))
      fun ξ => jc_remainder_point b j (r ξ) hb hj
  have hpos : 0 ≤ ‖j‖ ^ 2 * (∫ ξ : 𝕊, ⟪r ξ, b⟫ ^ 2 ∂μ) :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  unfold p y
  rw [hs j, hs b]
  linarith only [hjoint, hpos]

end HarmonicMap
