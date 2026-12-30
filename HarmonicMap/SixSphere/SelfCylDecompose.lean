module

public import HarmonicMap.SixSphere.SelfCylBlocks
public import HarmonicMap.SixSphere.SelfCylSelectedMass
public import HarmonicMap.SixSphere.SelfCylSelectedEnergy
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# Round mass and energy for every angular projection

III.2A.1 and III.4E.3 of `main.tex`. All angular components
use a common orthogonal decomposition of each round eigenspace.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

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

/-- Simultaneous mass Parseval and energy bounds for the projected profiles. -/
theorem self_cyl_decompose {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) {V D : ℕ → ℝ → 𝓗}
    (hv : ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, V i t = (sphericalHarmonic 5 i).starProjection (U t)) ∧
      ContinuousOn (V i) (Icc (-1) 1) ∧ ContinuousOn (D i) (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (V i) ((1 - t ^ 2)⁻¹ • D i t) t) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => (sphericalHarmonic 6 j).starProjection φ
    let Q := fun i => (sphericalHarmonic 5 i).starProjection
    let A := fun i t => (‖D i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V i t‖ ^ 2) / (1 - t ^ 2)
    ∃ (W : ℕ → ℝ → 𝓗) (p : ℕ → ℕ → 𝓛),
      (∀ j, W j ∈ selfCylSpan j ∧ selfCylProfile e (P j) (W j)) ∧
      (∀ j i, p j i ∈ sphericalHarmonic 6 j ∧
        selfCylProfile e (p j i) (fun z => Q i (W j z)) ∧ (j < i → p j i = 0)) ∧
      (∀ j, (∑ i ∈ Finset.range (j + 1), p j i) = P j ∧
        (∑ i ∈ Finset.range (j + 1), ‖p j i‖ ^ 2) = ‖P j‖ ^ 2 ∧
        ∀ i k, i ≠ k → ⟪p j i, p j k⟫ = 0) ∧
      ∀ i, HasSum (fun j => ‖p j i‖ ^ 2) (∫ t, ‖V i t‖ ^ 2 ∂ν) ∧
        Integrable (A i) ν ∧ Summable (fun j => sphericalEigenvalue 6 j * ‖p j i‖ ^ 2) ∧
        (∫ t, A i t ∂ν) ≤ ∑' j, sphericalEigenvalue 6 j * ‖p j i‖ ^ 2 := by
  intro a ν P Q A
  obtain ⟨W, p, hw, hp, hr⟩ := self_cyl_blocks e φ
  refine ⟨W, p, hw, ?_, hr, fun i => ?_⟩
  · exact fun j i => ⟨(hp j i).1, (hp j i).2.1, (hp j i).2.2.2.2.2⟩
  obtain ⟨hV, cv, cd, dv⟩ := hv i
  have hm := fun j => (hp j i).1
  have hg := fun j => (hp j i).2.2.1
  have ho := fun j => (hp j i).2.2.2.1
  have hn := fun j => (hp j i).2.2.2.2.1
  refine ⟨?_, self_cyl_selected_energy (p := fun j => p j i) (W := W) h i
    hm hg ho hn cv cd hV dv⟩
  have he : (∫ t, ‖V i t‖ ^ 2 ∂ν) = ∫ t, ‖Q i (U t)‖ ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
    exact congrArg (fun x : 𝓗 => ‖x‖ ^ 2) (hV t ⟨by nlinarith only [ht], by nlinarith only [ht]⟩)
  rw [he]
  exact self_cyl_selected_mass (p := fun j => p j i) (W := W) h i
    hm (fun j => (hp j i).2.1) hg ho hn (cv.congr fun t ht => (hV t ht).symm)

end HarmonicMap
