module

public import HarmonicMap.SixSphere.SelfSCCollect
public import HarmonicMap.SixSphere.SelfSCSplit
public import HarmonicMap.SixSphere.SelfFEVector
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The strong current estimate

III.5C.3 of `main.tex`. Insert (FE2) into the current inequality, returning
six units of the weighted projection to (XO) and the shifted mass
to (WH9). Both positive squares remain available in later estimates.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼


/-- The strong even estimate (SC3), with the mixed norm loss omitted. -/
theorem self_sc_three (a : 𝔼) (ha : ‖a‖ = 1) {b m : 𝔽} {F X Y D : ℝ → 𝔽}
    (hF : ContinuousOn F (Icc (-1) 1)) (hX : ContinuousOn X (Icc (-1) 1))
    (hY : ContinuousOn Y (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ i, ∀ t ∈ Icc (-1) 1, F (-t) i = F t i)
    (hf : ∀ i, ∀ t ∈ Ioo (-1) 1, HasDerivAt (fun z => F z i) (X t i / (1 - t ^ 2)) t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt Y ((1 - t ^ 2)⁻¹ • D t) t)
    {c d : ℝ} (hc : 6.3536 ≤ c) (hp : 0.01 ≤ d) (α q l R : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    (∀ i, (∫ t, F t i ∂ν) = m i) →
    (∀ i, 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i) →
    let v := m + (0.2 : ℝ) • b
    let P := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let p := fun t => F t - P t
    let g := fun t => X t - (21 / 4 * t * s t) • b
    let Δ := ∫ t, s t * ‖F t - (m + ((s t)⁻¹ - 5 / 4) • b)‖ ^ 2 ∂ν
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let S := (-75 * 1.69 - 2 * (8.67 + 1.02 / 7)) * ⟪m, j⟫ - 2.04 / 14 * ⟪b, j⟫
    let U := fun t => Y t + (1 / Real.sqrt 5) • P t
    let T := fun t => D t + (45 * Real.sqrt 5 / 66 * (t * (1 - 0.8 * t ^ 2))) • b
    let E := ∫ t, ‖g t‖ ^ 2 / s t ∂ν
    let M := ∫ t, ‖p t‖ ^ 2 ∂ν
    (α - d) * E + (2.2 - q - 15.25 * l * R) * M +
      14 * (∫ t, ‖U t‖ ^ 2 ∂ν) + 5.5 * (∫ t, ‖T t‖ ^ 2 ∂ν) +
      (4.138 + selfFEValue d) * ‖b‖ ^ 2 + 140.147 * ‖v‖ ^ 2 - 0.722 * ⟪b, v⟫ -
      0.065 * ‖j‖ ^ 2 ≤
      (∫ t, selfFEForm c t ‖X t‖ ‖F t‖ ∂ν) + α * E +
      (∫ t, selfSCForm b m t (F t) (Y t) (D t) ∂ν) + S - 9.14 * ‖j‖ ^ 2 -
      (6 * Δ + (q + 15.25 * l * R) * M) -
      ((∫ t, (2 + 10 * s t) * ‖p t‖ ^ 2 ∂ν) + 12 * (∫ t, ‖U t‖ ^ 2 ∂ν)) := by
  intro ν s hm hb v P p g Δ j S U T E M
  have h₁ := self_fe_vector a ha (F := F) (D := X)
    (fun i => (PiLp.continuous_apply 2 (fun _ : Fin 6 => ℝ) i).comp_continuousOn hF)
    (fun i => (PiLp.continuous_apply 2 (fun _ : Fin 6 => ℝ) i).comp_continuousOn hX)
    he hf hc hp hm hb
  have h₂ := self_sc_collect a ha hF hY hD hd hm hb
  obtain ⟨h₃, h₄⟩ := self_sc_split a ha b m hF hY hD
  rw [h₃] at h₁
  rw [h₄] at h₂
  dsimp only [S, Δ, E, M, j, T, U, p, g, P, v, s, ν]
  dsimp only at h₁ h₂
  linear_combination h₁ + h₂

end HarmonicMap
