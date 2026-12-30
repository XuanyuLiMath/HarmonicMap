module

public import HarmonicMap.SixSphere.SelfSCIntegrated
public import HarmonicMap.SixSphere.SelfSCLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The even strong current after paying for the test

III.5C.3 of `main.tex`. Restore the exact two low moments. The bound
uses no mixed norm loss, so the term allowed in (SC3) is spare.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Combine the current and the lowering quadratic with the last 30 units of Δ. -/
theorem self_sc_collect (a : 𝔼) (ha : ‖a‖ = 1) {b m : 𝔽} {F Y D : ℝ → 𝔽}
    (hF : ContinuousOn F (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt Y ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let v := m + (0.2 : ℝ) • b
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) • b
    let Δ := ∫ t, s t * ‖F t - P t‖ ^ 2 ∂ν
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let S := (-75 * 1.69 - 2 * (8.67 + 1.02 / 7)) * ⟪m, j⟫ - 2.04 / 14 * ⟪b, j⟫
    let L := (-90.7) * ‖m‖ ^ 2 + 7.1 * ⟪m, b⟫ - 3.36 * ‖b‖ ^ 2
    (∀ i, (∫ t, F t i ∂ν) = m i) →
    (∀ i, 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i) →
    (∫ t, selfSCShift b m t (Y t) (D t) ∂ν) +
      (4.138 * ‖b‖ ^ 2 + 140.147 * ‖v‖ ^ 2 - 0.722 * ⟪b, v⟫ - 0.065 * ‖j‖ ^ 2) ≤
      30 * Δ + (∫ t, selfSCForm b m t (F t) (Y t) (D t) ∂ν) + S - 9.14 * ‖j‖ ^ 2 +
      L + 0.011 * ‖b‖ ^ 2 + 0.65 * ‖v‖ ^ 2 + (-0.26 + 45.53 / 7 - 7.1) * ⟪b, v⟫ := by
  intro ν s v P Δ j S L hm hb
  let M := 75 * Real.pi / 256
  let Q := 6 / 7 * ‖m‖ ^ 2 - 1 / 7 * ⟪m, b⟫ + 5 / 56 * ‖b‖ ^ 2
  let K := 5.2 * (0.2275 * ‖b‖ ^ 2 - 0.4 * ⟪b, v⟫ + ‖v‖ ^ 2) +
      (45 ^ 2 * 5 / 792) * (1 / 7 - 1.6 / 21 + 0.64 * 5 / 231) * ‖b‖ ^ 2
  let W := ⟪(214 : ℝ) • b + (15 : ℝ) • v, m⟫ -
      ⟪(178 : ℝ) • b + (251 : ℝ) • v, (6 / 7 : ℝ) • m - (1 / 14 : ℝ) • b⟫
  let R := selfSCBB M * ‖b‖ ^ 2 + 2 * selfSCBV M * ⟪b, v⟫ + selfSCVV M * ‖v‖ ^ 2
  have hi : (∫ t, selfSCShift b m t (Y t) (D t) ∂ν) - K + (W - R / 24) ≤
      30 * Δ + 6 * Q + (∫ t, selfSCForm b m t (F t) (Y t) (D t) ∂ν) :=
    self_sc_integrated a ha hF hY hD hd hm hb
  have hl : 4.138 * ‖b‖ ^ 2 + 140.147 * ‖v‖ ^ 2 - 0.722 * ⟪b, v⟫ - 0.065 * ‖j‖ ^ 2 ≤
      L + 0.011 * ‖b‖ ^ 2 + 0.65 * ‖v‖ ^ 2 +
      (-0.26 + 45.53 / 7 - 7.1) * ⟪b, v⟫ + S - 9.14 * ‖j‖ ^ 2 - 6 * Q - K + W - R / 24 :=
    self_sc_low b m
  linarith only [hi, hl]

end HarmonicMap
