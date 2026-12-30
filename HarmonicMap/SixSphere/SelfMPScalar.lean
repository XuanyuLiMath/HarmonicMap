module

public import HarmonicMap.SixSphere.SelfMPCharge
public import HarmonicMap.SixSphere.SelfMPModes
import Mathlib.Tactic.Ring

/-!
# The scalar radial completion

III.6B.4 of `main.tex`. Combine the explicit Schur complement with the tail
square after removing the first mode by centering.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Regroup the contributions of the two orthogonal projections and their complement. -/
private theorem mp_reorder (η E m t X Y U V P Q : ℝ) :
    η * E + m * X + U + t * P + (m * Y + V + 50.4 * t * Q) =
      η * E + m * (Y + X) + (V + U) + t * (P + 50.4 * Q) := by
  ring

/-- One coordinate of (FL3), after the use of the energy estimate (ET2). -/
theorem self_mp_scalar (a : 𝔼) (ha : ‖a‖ = 1)
    {W F : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hf : ContinuousOn F (Icc (-1) 1))
    {η Z t m : ℝ} (he : 0 ≤ η) (hz : 0 < Z) (ht : 0 ≤ t) (hm : Z ≤ m + 11.68 * t)
    (d c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let y := ∫ z, selfMGThree z * W z ∂ν
    let w := ∫ z, selfMGFive z * W z ∂ν
    (∫ z, Real.sqrt (1 - z ^ 2) * W z ∂ν) = 0 →
    selfMPResult ν η Z t d c F ≤
      η * (selfMGD * (y - selfMGC / selfMGD * w) ^ 2) +
        m * (∫ z, W z ^ 2 ∂ν) + (∫ z, F z * W z ∂ν) + t * selfMOPrice ν W d c := by
  intro ν y w h₀
  let A := ∫ z, selfMGThree z * F z ∂ν
  let B := ∫ z, selfMGFive z * F z ∂ν
  have h₁ : (∫ z, selfMOOne z * W z ∂ν) = 0 := by
    simp_rw [selfMOOne, div_mul_eq_mul_div]
    rw [integral_div, h₀, zero_div]
  have hu : selfMOTail ν W + (y ^ 2 + w ^ 2) = ∫ z, W z ^ 2 ∂ν := by
    unfold selfMOTail
    rw [h₁]
    unfold y w
    ring
  have hv : selfMPPair ν F W + (A * y + B * w) = ∫ z, F z * W z ∂ν := by
    unfold selfMPPair
    rw [h₁]
    unfold A B y w
    ring
  have h := add_le_add (self_mp_modes he hz ht y w A B c (selfMPFive * d))
    (self_mp_charge a ha hw hf hz ht d)
  have hx := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hm)
    (show 0 ≤ ∫ z, W z ^ 2 ∂ν from integral_nonneg fun _ => sq_nonneg _)
  rw [mul_assoc η selfMGD, mp_reorder, hu, hv] at h
  dsimp only [selfMPResult, selfMOPrice]
  rw [self_mp_five a ha hw d, add_sub_assoc]
  refine le_trans ?_ (add_le_add (add_le_add (add_le_add le_rfl hx) le_rfl) le_rfl)
  refine h.trans_eq ?_
  unfold y w
  ring

end HarmonicMap
