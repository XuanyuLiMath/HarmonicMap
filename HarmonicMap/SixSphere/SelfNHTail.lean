module

public import HarmonicMap.Defs.SelfNH
public import HarmonicMap.SixSphere.SelfMPPair
import HarmonicMap.SixSphere.SelfMPTail
import HarmonicMap.SixSphere.SelfNHSeven
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The tail after degree seven

III.7B.5 of `main.tex`. Remove the seventh unit mode from the
three-mode remainder and expand its squared norm under a shift.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem nh_seven_continuous : ContinuousOn selfNHSeven (Icc (-1) 1) := by
  unfold selfNHSeven
  fun_prop

/-- Nonnegativity of the squared remainder used in (7B.4) and (7B.5). -/
theorem self_nh_tail (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    0 ≤ selfNHTail ν F := by
  intro ν
  let d := ∫ z, selfNHSeven z * F z ∂ν
  obtain ⟨h₇, h₁, h₃, h₅⟩ := self_nh_seven a ha
  have hp : selfMPPair ν F selfNHSeven = d := by
    rw [self_mp_swap, selfMPPair, h₁, h₃, h₅]
    simp only [zero_mul, sub_zero, d]
  have ht : selfMOTail ν selfNHSeven = 1 := by
    unfold selfMOTail
    rw [h₇, h₁, h₃, h₅]
    ring
  have hc : ContinuousOn (fun z => F z + (-d) * selfNHSeven z) (Icc (-1) 1) :=
    hf.add (continuousOn_const.mul nh_seven_continuous)
  refine (self_mp_tail a ha hc).trans_eq ?_
  rw [self_mp_shift a ha hf nh_seven_continuous, hp, ht]
  unfold selfNHTail d
  ring

/-- The shifted tail pairing also removes the product of the seventh coefficients. -/
theorem self_nh_shift (a : 𝔼) (ha : ‖a‖ = 1)
    {F G : ℝ → ℝ} (hf : ContinuousOn F (Icc (-1) 1)) (hg : ContinuousOn G (Icc (-1) 1))
    (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNHTail ν (fun z => F z + c * G z) =
      selfNHTail ν F + 2 * c * (selfMPPair ν F G -
        (∫ z, selfNHSeven z * F z ∂ν) * (∫ z, selfNHSeven z * G z ∂ν)) +
      c ^ 2 * selfNHTail ν G := by
  intro ν
  unfold selfNHTail
  rw [self_mp_shift a ha hf hg c, self_mp_line a ha nh_seven_continuous hf hg c]
  ring

end HarmonicMap
