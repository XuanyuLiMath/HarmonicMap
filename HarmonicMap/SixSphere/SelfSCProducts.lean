module

public import HarmonicMap.SixSphere.SelfSCIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The three integrals of the affine test error

III.5C.3 of `main.tex`. Evaluate the products by applying the two
inverse radius moments and the finite sums up to degree ten.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The first diagonal of the integrated form before division by 24. -/
theorem self_sc_bb (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    Integrable (fun t => selfSCB (r t) ^ 2 / s t) ν ∧
      (∫ t, selfSCB (r t) ^ 2 / s t ∂ν) = selfSCBB (75 * Real.pi / 256) := by
  let c : ℕ → ℝ
    | 0 => 3499.30353796875
    | 1 => -1050.7116740625
    | 2 => -416.34404940234375
    | 3 => 279.8193380625
    | 4 => -21.306850284375
    | 5 => -7.2919576875
    | 6 => 0.5497050459375
    | 7 => -0.6395750625
    | 8 => 0.205874026875
    | 10 => 0.00459514515625
    | _ => 0
  refine self_sc_integral a ha (fun r => selfSCB r ^ 2)
    968.9990765625 (-3230.69731875) 11 c selfSCBB ?_ ?_
  · intro r
    norm_num [selfSCB, Finset.sum_range_succ, c]
    ring
  · intro M
    norm_num [Finset.sum_range_succ, c, selfWRMoment, selfSCBB]
    ring

/-- The signed mixed entry of the integrated form before division by 24. -/
theorem self_sc_bv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    Integrable (fun t => selfSCB (r t) * selfSCV (r t) / s t) ν ∧
      (∫ t, selfSCB (r t) * selfSCV (r t) / s t ∂ν) = selfSCBV (75 * Real.pi / 256) := by
  let c : ℕ → ℝ
    | 0 => -21600.2357015625
    | 1 => 10207.488851953125
    | 2 => 1089.984168984375
    | 3 => -1562.702486953125
    | 4 => 121.7848709375
    | 5 => 23.606310234375
    | 6 => 9.07015460625
    | 7 => 2.057160703125
    | 8 => -0.14416765
    | 10 => -0.003169065625
    | _ => 0
  refine self_sc_integral a ha (fun r => selfSCB r * selfSCV r)
    (-3592.25775) 15265.7347734375 11 c selfSCBV ?_ ?_
  · intro r
    norm_num [selfSCB, selfSCV, Finset.sum_range_succ, c]
    ring
  · intro M
    norm_num [Finset.sum_range_succ, c, selfWRMoment, selfSCBV]
    ring

/-- The second diagonal of the integrated form before division by 24. -/
theorem self_sc_vv (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    Integrable (fun t => selfSCV (r t) ^ 2 / s t) ν ∧
      (∫ t, selfSCV (r t) ^ 2 / s t ∂ν) = selfSCVV (75 * Real.pi / 256) := by
  let c : ℕ → ℝ
    | 0 => 123223.6544765625
    | 1 => -82590.623203125
    | 2 => 5817.5581671875
    | 3 => 8720.164078125
    | 4 => 401.4797403125
    | 5 => -30.629484375
    | 6 => -12.770971625
    | 7 => -2.533265625
    | 8 => 0.10093325
    | 10 => 0.0021855625
    | _ => 0
  refine self_sc_integral a ha (fun r => selfSCV r ^ 2)
    13317.16 (-68785.6125) 11 c selfSCVV ?_ ?_
  · intro r
    norm_num [selfSCV, Finset.sum_range_succ, c]
    ring
  · intro M
    norm_num [Finset.sum_range_succ, c, selfWRMoment, selfSCVV]
    ring

end HarmonicMap
