module

public import HarmonicMap.SixSphere.SelfSCRegular
public import HarmonicMap.SixSphere.SelfSCIntegrate
public import HarmonicMap.SixSphere.SelfSCIBP
public import HarmonicMap.SixSphere.SelfSCMoments
public import HarmonicMap.SixSphere.SelfSCDelta
public import HarmonicMap.SixSphere.SelfSCResidual
public import HarmonicMap.SixSphere.SelfSCSlice
public import HarmonicMap.SixSphere.SelfSCCost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The integrated strong current and the two positive squares

III.5C.3 of `main.tex`. Use the two scalar moment identities in each
coordinate. Charge 24 units of the weighted error to the mixed term
and six to the affine test.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The current estimate before the low coefficients are collected. -/
theorem self_sc_integrated (a : 𝔼) (ha : ‖a‖ = 1) {b m : 𝔽} {F Y D : ℝ → 𝔽}
    (hF : ContinuousOn F (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt Y ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let v := m + (0.2 : ℝ) • b
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) • b
    let Δ := ∫ t, s t * ‖F t - P t‖ ^ 2 ∂ν
    let M := 75 * Real.pi / 256
    let Q := 6 / 7 * ‖m‖ ^ 2 - 1 / 7 * ⟪m, b⟫ + 5 / 56 * ‖b‖ ^ 2
    let K := 5.2 * (0.2275 * ‖b‖ ^ 2 - 0.4 * ⟪b, v⟫ + ‖v‖ ^ 2) +
      (45 ^ 2 * 5 / 792) * (1 / 7 - 1.6 / 21 + 0.64 * 5 / 231) * ‖b‖ ^ 2
    let W := ⟪(214 : ℝ) • b + (15 : ℝ) • v, m⟫ -
      ⟪(178 : ℝ) • b + (251 : ℝ) • v, (6 / 7 : ℝ) • m - (1 / 14 : ℝ) • b⟫
    let R := selfSCBB M * ‖b‖ ^ 2 + 2 * selfSCBV M * ⟪b, v⟫ + selfSCVV M * ‖v‖ ^ 2
    (∀ i, (∫ t, F t i ∂ν) = m i) →
    (∀ i, 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i) →
    (∫ t, selfSCShift b m t (Y t) (D t) ∂ν) - K + (W - R / 24) ≤
      30 * Δ + 6 * Q + (∫ t, selfSCForm b m t (F t) (Y t) (D t) ∂ν) := by
  intro ν s v P Δ M Q K W R hm hb
  have hf (i : Fin 6) : ContinuousOn (fun t => F t i) (Icc (-1) 1) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 6 => ℝ) i).comp_continuousOn hF
  obtain ⟨iA, iK, iU, iL, ip, iq⟩ := self_sc_regular a ha b m hF hY hD
  obtain ⟨iW, hw⟩ := self_sc_linear a ha hf hm hb
  obtain ⟨iR, hr⟩ := self_sc_residual a ha b v
  obtain ⟨iV, hv⟩ := self_sc_delta a ha hf hm hb
  have hk : (∫ t, selfSCCost b m t ∂ν) = K := self_sc_cost a ha b m
  have ht := self_sc_integrate (45 * Real.sqrt 5 / 6) iA iK iW iR iU iV iL ip iq
    (self_sc_ibp a ha b hY hD hd)
    ((self_angular_poles a ha).1.mono fun t h => self_sc_slice b m h (F t) (Y t) (D t))
  rw [hk, hw, hr] at ht
  refine ht.trans_eq ?_
  change Δ = (∫ t, s t * ‖F t‖ ^ 2 ∂ν) - Q at hv
  change 6 * (∫ t, s t * ‖F t‖ ^ 2 ∂ν) + 24 * Δ + _ = _
  rw [sub_eq_iff_eq_add.mp hv.symm]
  ring

end HarmonicMap
