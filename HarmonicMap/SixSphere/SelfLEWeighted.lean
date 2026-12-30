module

public import HarmonicMap.SixSphere.SelfLESquare
import HarmonicMap.SixSphere.SelfLEEnergy
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# The integrated energy comparison for the linear terms

III.6B.1 of `main.tex`, (6B.1). Integrate the multiplier comparison
against the squared radial derivative. The shifted square supplies
the last term in the coefficient of the squared profile.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem le_derivative_bound (a : 𝔼) (ha : ‖a‖ = 1) {D : ℝ → ℝ}
    (hd : ContinuousOn D (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let R := fun t => 25 / 9 * ((13 + 6 * x t) ^ 2 / 20 + 256 / 280)
    let B := fun t => 6.3536 + 1.14 * s t
    let D₁ := (25 / 9 : ℝ) * (19 ^ 2 / 20 + 256 / 280)
    let χ := D₁ / 6.3536
    (∫ t, x t * R t * D t ^ 2 ∂ν) + (D₁ + 1.14 * χ) * (∫ t, s t * D t ^ 2 ∂ν) +
      26.66 * (∫ t, x t * s t * D t ^ 2 ∂ν) ≤ χ * (∫ t, B t * D t ^ 2 ∂ν) := by
  intro ν x s R B D₁ χ
  let A := fun t => x t * R t * D t ^ 2
  let S := fun t => s t * D t ^ 2
  let X := fun t => x t * s t * D t ^ 2
  let U := fun t => B t * D t ^ 2
  let c := D₁ + 1.14 * χ
  have iA : Integrable A ν := self_pair_integrable a ha (by unfold A R x; fun_prop)
  have iS : Integrable S ν := self_pair_integrable a ha (by unfold S s x; fun_prop)
  have iX : Integrable X ν := self_pair_integrable a ha (by unfold X s x; fun_prop)
  have iU : Integrable U ν := self_pair_integrable a ha (by unfold U B s x; fun_prop)
  have iAS : Integrable (fun t => A t + c * S t) ν := iA.add (iS.const_mul c)
  have h : (∫ t, A t + c * S t + 26.66 * X t ∂ν) ≤ ∫ t, χ * U t ∂ν := by
    refine integral_mono_ae (iAS.add (iX.const_mul _)) (iU.const_mul _) ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have h₀ : x t * R t + c * s t + 26.66 * x t * s t ≤ χ * B t :=
      (self_le_d (x t) (sq_nonneg t) (sub_nonneg.mp ht.le)).2
    change A t + c * S t + 26.66 * X t ≤ χ * U t
    unfold A S X U
    linarith only [mul_le_mul_of_nonneg_right h₀ (sq_nonneg (D t))]
  rw [integral_add iAS (iX.const_mul _), integral_add iA (iS.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  exact h

/-- Estimate (6B.1) under the two radial gap bounds. -/
theorem self_le_weighted (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Ioo (-1) 1, HasDerivAt W ((1 - t ^ 2)⁻¹ * D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let R := fun t => 25 / 9 * ((13 + 6 * x t) ^ 2 / 20 + 256 / 280)
    let B := fun t => 6.3536 + 1.14 * s t
    let L := fun t => 417 - 624 * s t + 26.66 * x t * s t * (9 - 24 * x t)
    let E := (∫ t, B t * D t ^ 2 ∂ν) - 50.2 * (∫ t, W t ^ 2 ∂ν) -
      13.5 * (∫ t, s t * W t ^ 2 ∂ν)
    0 ≤ E → 11.856 * (∫ t, s t * W t ^ 2 ∂ν) ≤ (∫ t, s t * D t ^ 2 ∂ν) →
      (∫ t, x t * R t * D t ^ 2 ∂ν) ≤ 8.30 * E + ∫ t, L t * W t ^ 2 ∂ν := by
  intro ν x s R B L E hE hg
  let F := fun t => W t ^ 2
  let G := fun t => s t * W t ^ 2
  let H := fun t => x t * s t * (9 - 24 * x t) * W t ^ 2
  have hm : 0 ≤ ∫ t, F t ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hn : 0 ≤ ∫ t, G t ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact mul_nonneg ht.le (sq_nonneg (W t))
  have hs : 0 ≤ (∫ t, x t * s t * D t ^ 2 ∂ν) + ∫ t, H t ∂ν := by
    refine le_trans ?_ (self_le_square a ha hw hd he).le
    apply integral_nonneg_of_ae
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact mul_nonneg (mul_nonneg (sq_nonneg t) ht.le) (sq_nonneg _)
  have hx : 0 ≤ 26.66 * (∫ t, x t * s t * D t ^ 2 ∂ν) + 26.66 * (∫ t, H t ∂ν) := by
    rw [← mul_add]
    exact mul_nonneg (by norm_num) hs
  have h := self_le_energy (A := ∫ t, x t * R t * D t ^ 2 ∂ν)
    (D := ∫ t, B t * D t ^ 2 ∂ν) hm hn hE rfl hg hx (le_derivative_bound a ha hd)
  have iF : Integrable F ν := self_pair_integrable a ha (hw.pow 2)
  have iG : Integrable G ν := self_pair_integrable a ha (by unfold G s x; fun_prop)
  have iH : Integrable H ν := self_pair_integrable a ha (by unfold H s x; fun_prop)
  have iFG : Integrable (fun t => 417 * F t - 624 * G t) ν :=
    (iF.const_mul _).sub (iG.const_mul _)
  have hl (t : ℝ) : L t * W t ^ 2 = 417 * F t - 624 * G t + 26.66 * H t := by
    unfold L F G H
    ring
  simp_rw [hl]
  rw [integral_add iFG (iH.const_mul _), integral_sub (iF.const_mul _) (iG.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  linarith only [h]

end HarmonicMap
