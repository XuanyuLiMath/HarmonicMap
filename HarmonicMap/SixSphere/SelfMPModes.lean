module

public import HarmonicMap.Defs.SelfMP
public import HarmonicMap.SixSphere.SelfMPSchur
public import HarmonicMap.SixSphere.SelfMGDiagonal
public import HarmonicMap.SixSphere.SelfHRRadialFive
public import HarmonicMap.SixSphere.SelfMPPair
import Mathlib.Tactic.Ring

/-!
# Completing the two distinguished modes

III.6B.4 and III.7C.2 of `main.tex`. The shift of the fifth mode changes both the
linear coefficient and the constant term.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two-mode lower bound with both shifts included. -/
theorem self_mp_modes {η Z t : ℝ} (he : 0 ≤ η) (hz : 0 < Z) (ht : 0 ≤ t)
    (y w a b c r : ℝ) :
    selfMPModes η Z t r (a + t * c) (b + 37.6 * t * r) ≤
      η * selfMGD * (y - selfMGC / selfMGD * w) ^ 2 +
      (Z - 11.68 * t) * (y ^ 2 + w ^ 2) + (a * y + b * w) +
      t * (11.68 * y ^ 2 + c * y + 18.8 * (w + r) ^ 2) := by
  obtain ⟨hD, hQ⟩ := self_mp_positive hz he ht
  have h := self_mp_schur Z η t y w (a + t * c) (b + 37.6 * t * r) hD hQ
  refine le_trans (le_of_eq ?_) ((add_le_add_right h (18.8 * t * r ^ 2)).trans_eq ?_)
  · dsimp only [selfMPModes]
    ring
  · ring

/-- The fifth radial coefficient of a profile plus a constant. -/
theorem self_mp_five (a : 𝔼) (ha : ‖a‖ = 1)
    {W : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (d : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, selfMGFive z * (W z + d) ∂ν) =
      (∫ z, selfMGFive z * W z ∂ν) + selfMPFive * d := by
  intro ν
  have h₅ := self_mg_mode.2.2.1
  have he : (∫ z, selfMGFive z ∂ν) = selfMPFive := by
    rw [show selfMGFive = _ from funext self_mg_five]
    exact (self_hr_radial_five a ha).2.2
  have h := self_mp_line a ha h₅.continuousOn hw (continuousOn_const (c := (1 : ℝ))) d
  simp only [mul_one] at h
  rw [h, he, mul_comm d]

end HarmonicMap
