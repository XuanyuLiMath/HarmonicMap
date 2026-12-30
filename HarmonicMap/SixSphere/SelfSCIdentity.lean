module

public import HarmonicMap.SixSphere.SelfSCConstant
public import HarmonicMap.SixSphere.SelfSCEven
public import HarmonicMap.SixSphere.SelfSCRegular
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The strong correction and the assigned quadratic

III.5C.3 of `main.tex`. Recover the actual linear functional before
deducting the squared norm of j. Keep the coupling to the even
lowering component with its original sign.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- The linear part of (2B.2), combined with the terms assigned in (AK0) and (SC3). -/
theorem self_sc_identity (a : 𝔼) (ha : ‖a‖ = 1) {m b : 𝔽} {V G F Y D : ℝ → 𝔽}
    (cV : ContinuousOn V (Icc (-1) 1)) (cG : ContinuousOn G (Icc (-1) 1))
    (hF : ContinuousOn F (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1))
    (hf : ∀ t, F t = (1 / 2 : ℝ) • (V t + V (-t)))
    (hg : ∀ t, (1 / 6 : ℝ) • (F t + Real.sqrt 5 • Y t) = (1 / 2 : ℝ) • (G t + G (-t))) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let W := fun t => (30.15375 - 3.2385 * s t - 0.14025 * s t ^ 2) •
      (s t • m + (1 - 1.25 * s t) • b)
    let E := fun t => (2 : ℝ) • W t + (62.4 : ℝ) • P t +
      (45 * (-1 + 9.4 * t ^ 2 - 7.2 * (t ^ 2) ^ 2)) • b
    let A := fun t => (63.75 * (1 + 0.10 * t ^ 2) * Real.sqrt (s t)) • j + selfPairP b v t
    let L := fun t => -2 * (8.67 + 1.02 * t ^ 2) * ⟪V t, j⟫ +
      (⟪V t, A t⟫ + ⟪G t, E t⟫)
    let K := fun t => -Real.sqrt 5 / 3 * (30.15375 * s t - 3.2385 * s t ^ 2 -
      0.14025 * s t ^ 3) * ⟪F t, Y t⟫ +
        ((26 + 5.28 * s t) * ‖Y t‖ ^ 2 + 5.5 * ‖D t‖ ^ 2)
    let S := (-75 * 1.69 - 2 * (8.67 + 1.02 / 7)) * ⟪m, j⟫ - 2.04 / 14 * ⟪b, j⟫
    (∀ i, (∫ t, F t i ∂ν) = m i) →
    (∀ i, 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i) →
    (∫ t, selfSCForm b m t (F t) (Y t) (D t) ∂ν) + S =
      (-75 * 1.69 * ⟪m, j⟫ + ∫ t, L t ∂ν) + ∫ t, K t ∂ν := by
  intro ν s v j P W E A L K S hm hb
  have cs : Continuous s := by unfold s; fun_prop
  have cP : Continuous P := by unfold P; fun_prop
  have cW : Continuous W := by unfold W; fun_prop
  have cE : Continuous E := by unfold E; fun_prop
  have cA : Continuous A := by unfold A selfPairP; fun_prop
  have ea : ∀ t, A (-t) = A t := by intro t; simp only [A, selfPairP, s, neg_sq]
  have ee : ∀ t, E (-t) = E t := by intro t; simp only [E, W, P, s, neg_sq]
  let Z := fun t => -2 * (8.67 + 1.02 * t ^ 2) * ⟪F t, j⟫
  let U := fun t => ⟪F t, A t⟫ + ⟪(1 / 2 : ℝ) • (G t + G (-t)), E t⟫
  have hz : Integrable Z ν := by
    apply self_pair_integrable a ha
    unfold Z
    fun_prop
  have hk : Integrable K ν := by
    apply self_pair_integrable a ha
    unfold K
    fun_prop
  have hl : (∫ t, Z t + U t ∂ν) = ∫ t, L t ∂ν :=
    self_sc_even a ha j cV cG cA cE ea ee hf
  have hu : Integrable U ν := by
    apply self_pair_integrable a ha
    simp only [U, ← hg]
    fun_prop
  have he (t : ℝ) : selfSCForm b m t (F t) (Y t) (D t) = U t + K t := by
    change (⟪F t, A t⟫ + ⟪(1 / 6 : ℝ) • (F t + Real.sqrt 5 • Y t), E t⟫ -
      Real.sqrt 5 / 3 * (30.15375 * s t - 3.2385 * s t ^ 2 -
        0.14025 * s t ^ 3) * ⟪F t, Y t⟫) +
        ((26 + 5.28 * s t) * ‖Y t‖ ^ 2 + 5.5 * ‖D t‖ ^ 2) = _
    unfold U K
    rw [hg]
    ring
  have hc : (∫ t, Z t ∂ν) = -2 * (8.67 + 1.02 / 7) * ⟪m, j⟫ - 2.04 / 14 * ⟪b, j⟫ :=
    self_sc_constant a ha j hF hm hb
  rw [integral_add hz hu, hc] at hl
  simp_rw [he]
  rw [integral_add hu hk, ← hl]
  unfold S
  ring

end HarmonicMap
