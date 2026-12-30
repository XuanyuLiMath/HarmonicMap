module

public import HarmonicMap.SixSphere.SelfWHLowIntegrable
public import HarmonicMap.SixSphere.SelfWHLowReflect
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Ring

/-!
# Signed radial comparison in (WH10)

III.4F.3 of `main.tex`. Pair opposite heights. Keep the low
components of (WH6) and the original signed interaction.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

private theorem low_average (r A B : ℝ) :
    (2 * r * A + 2 * r * B) / 2 = r * (A + B) := by
  ring

/-- The signed low interaction is controlled by (WH9) and (WH10) up to the two shifts. -/
theorem self_wh_low_radial (a : 𝔼) (ha : ‖a‖ = 1) (b Y α : ℝ)
    {D Z V W E O : ℝ → 𝓗} (hd : ContinuousOn D (Icc (-1) 1))
    (hz : ContinuousOn Z (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (hw : ContinuousOn W (Icc (-1) 1)) (he : ContinuousOn E (Icc (-1) 1))
    (ho : ContinuousOn O (Icc (-1) 1))
    (hp : ∀ z ∈ Icc (-1 : ℝ) 1, E z = (2 : ℝ)⁻¹ • (V z - V (-z)) ∧
      O z = (2 : ℝ)⁻¹ • (V z + V (-z))) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun z : ℝ => z ^ 2
    let s := fun z => 1 - x z
    let r := fun z => Real.sqrt (s z)
    let C := fun i z => selfAWC i b Y (x z) - α * z * selfAWU i (x z)
    let R := selfWRSixR b Y
    let f := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (D z + D (-z)) - W z)
    let g := fun z => Real.sqrt 6 • ((2 : ℝ)⁻¹ • (D z - D (-z)))
    let U := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z z + Z (-z)) + W z)
    let T := fun z => (Real.sqrt 6 / Real.sqrt 5) • ((2 : ℝ)⁻¹ • (Z z - Z (-z)))
    let J := fun z => (10 * s z + 2) * ‖f z‖ ^ 2 + (6 * s z + 1) * ‖g z‖ ^ 2 +
      12 * ‖U z‖ ^ 2 + 15 * ‖T z‖ ^ 2
    let M := fun z => 2 * r z * (C 0 z * ⟪D z, V z⟫ + C 6 z * ⟪Z z, V z⟫)
    let N := fun z => selfWRSixD b Y (x z) * (‖E z‖ ^ 2 + ‖O z‖ ^ 2) -
      2 * (α * z) * selfWRFourC b Y (x z) * ⟪E z, O z⟫
    let L := fun z => 2 * (α * z) * r z * (selfAWU 6 (x z) - selfAWU 0 (x z)) * ⟪E z, W z⟫ +
      2 * r z * (selfAWC 0 b Y (x z) - selfAWC 6 b Y (x z)) * ⟪O z, W z⟫
    let K := fun z => selfWHTenD false (x z) R (α ^ 2) * ‖E z‖ ^ 2 +
      selfWHTenD true (x z) R (α ^ 2) * ‖O z‖ ^ 2 +
      2 * selfWHTenK (x z) R (α ^ 2) * ‖E z‖ * ‖O z‖
    Integrable J ν ∧ Integrable M ν ∧ Integrable N ν ∧ Integrable L ν ∧ Integrable K ν ∧
    (∫ z, N z ∂ν) - (∫ z, M z ∂ν) + (∫ z, L z ∂ν) ≤ (∫ z, J z ∂ν) + ∫ z, K z ∂ν := by
  intro ν x s r C R f g U T J M N L K
  obtain ⟨ij, im, iN, il, ik⟩ := self_wh_low_integrable a ha b Y α hd hz hv hw he ho
  refine ⟨ij, im, iN, il, ik, self_wh_low_reflect a ij im iN il ik ?_⟩
  filter_upwards [(self_angular_poles a ha).1] with z hz'
  have hx : x z ≤ 1 := (sub_pos.mp hz').le
  have h := self_wh_low_point b Y (x z) (α ^ 2) (α * z) (r z) (sq_nonneg _) hx
    (mul_pow α z 2) (Real.sq_sqrt hz'.le) (D z) (D (-z)) (Z z) (Z (-z)) (V z) (V (-z)) (W z)
  obtain ⟨he', ho'⟩ := hp z (abs_le.mp ((sq_le_one_iff_abs_le_one z).mp hx))
  have hr : r (-z) = r z := by unfold r s x; rw [neg_sq]
  have hc (i) : C i (-z) = selfAWC i b Y (x z) + α * z * selfAWU i (x z) := by
    unfold C x
    rw [neg_sq, mul_neg, neg_mul, sub_neg_eq_add]
  change N z - (M z + M (-z)) / 2 + L z ≤ J z + K z
  unfold N M L K
  rw [hr, hc 0, hc 6, low_average, he', ho', ← add_assoc]
  exact h

end HarmonicMap
