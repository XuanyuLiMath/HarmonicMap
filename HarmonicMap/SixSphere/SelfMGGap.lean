module

public import HarmonicMap.Defs.SelfMG
import HarmonicMap.SixSphere.SelfGapEvenMean
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Dropping the weighted part of the even energy

III.6B.4 of `main.tex`. Orthogonality to the radius sets the common
center in (AX6) to zero. Its two gaps control the basic form and the
remaining weighted part separately.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The basic quadratic form in (ET2) lies between zero and the full even energy. -/
theorem self_mg_gap (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, W (-t) = W t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, Real.sqrt (1 - t ^ 2) * W t ∂ν) = 0 →
      0 ≤ selfMGBase ν W D ∧ selfMGBase ν W D ≤ selfMGEnergy ν W D := by
  intro ν hz
  let s := fun t : ℝ => 1 - t ^ 2
  let m := (∫ t, Real.sqrt (s t) * W t ∂ν) / (75 * Real.pi / 256)
  have hm : m = 0 := by unfold m s; rw [hz, zero_div]
  obtain ⟨h₁, h₂⟩ := self_gap_even_mean a ha hw hD he hd
  change 8 * 0.988 * (∫ t, (W t - m) ^ 2 ∂ν) ≤ (∫ t, D t ^ 2 ∂ν) at h₁
  change 11.856 * (∫ t, s t * (W t - m) ^ 2 ∂ν) ≤ (∫ t, s t * D t ^ 2 ∂ν) at h₂
  simp only [hm, sub_zero] at h₁ h₂
  unfold selfMGBase
  constructor
  · have hw₀ : 0 ≤ ∫ t, W t ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    linarith only [h₁, hw₀]
  · have hw₁ : 0 ≤ ∫ t, s t * W t ^ 2 ∂ν := by
      apply integral_nonneg_of_ae
      filter_upwards [(self_angular_poles a ha).1] with t ht
      exact mul_nonneg ht.le (sq_nonneg _)
    have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
    have hi : Integrable (fun t => D t ^ 2) ν := self_pair_integrable a ha (hD.pow 2)
    have hj : Integrable (fun t => s t * D t ^ 2) ν :=
      self_pair_integrable a ha (cs.mul (hD.pow 2))
    have split : (∫ t, (6.3536 + 1.14 * s t) * D t ^ 2 ∂ν) =
        6.3536 * (∫ t, D t ^ 2 ∂ν) + 1.14 * (∫ t, s t * D t ^ 2 ∂ν) := by
      simp_rw [add_mul, mul_assoc]
      rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul]
    dsimp only [selfMGEnergy]
    unfold s at split h₂ hw₁
    linarith only [split, h₂, hw₁]

end HarmonicMap
