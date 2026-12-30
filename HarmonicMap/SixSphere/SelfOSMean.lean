module

public import HarmonicMap.SixSphere.SelfSCIntegral
public import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.Defs.SelfOS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact mean of the odd symmetric potential

III.5F.2 of `main.tex`. Use the signed height law with the
factor four times squared height over squared radius. The only
nonrational moment left in the comparison is the mean radius.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The first moment in (5F.4). -/
theorem self_os_mean (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let w := fun t : ℝ => 4 * t ^ 2 / (1 - t ^ 2)
    let F := fun t => w t * selfOSPotential (r t)
    Integrable F ν ∧ -0.616 < ∫ t, F t ∂ν := by
  intro ν r w F
  let P := fun x : ℝ => 4 * (1 - x ^ 2) * selfOSPotential x
  let V := fun M : ℝ =>
    191642062555933549 / 6177600000000000 -
    34374209 / 1000000 * M
  let c : ℕ → ℝ
    | 0 => 14746088543491 / 48000000000
    | 1 => 7696137 / 62500
    | 2 => -17666414496736337 / 28800000000000
    | 3 => 131056 / 3125
    | 4 => 1588198286795377 / 3200000000000
    | 5 => -469449 / 62500
    | 6 => -2072254994345131 / 7200000000000
    | 7 => -1026 / 625
    | 8 => 132019696885873 / 1200000000000
    | 10 => -77650076625979 / 3200000000000
    | 12 => 212856303 / 3200000000000
    | _ => 0
  have hp (x : ℝ) : P x = (3826364617 / 320000000) +
      (-2436302 / 15625) * x +
      x ^ 2 * ∑ j ∈ Finset.range 13, c j * x ^ j := by
    norm_num [Finset.sum_range_succ, c]
    unfold P selfOSPotential selfOSU selfOSU' selfOSPhi selfOSM selfOSCB selfOSCV selfOSB selfOSNu
    ring
  obtain ⟨i, h⟩ := self_sc_integral a ha P _ _ _ c V hp (by
    intro M
    norm_num [Finset.sum_range_succ, c, selfWRMoment, V]
    ring)
  have he : F =ᵐ[ν] fun t => P (r t) / (1 - t ^ 2) := by
    filter_upwards [(self_even_radius a ha).2.2.2.2.2.2] with t ht
    have hs : r t ^ 2 = 1 - t ^ 2 := ht.1
    unfold F w P
    rw [hs]
    ring
  refine ⟨i.congr he.symm, ?_⟩
  have h' : (∫ t, F t ∂ν) = V (75 * Real.pi / 256) := (integral_congr_ae he).trans h
  rw [h']
  unfold V
  linarith only [Real.pi_lt_d6]

end HarmonicMap
