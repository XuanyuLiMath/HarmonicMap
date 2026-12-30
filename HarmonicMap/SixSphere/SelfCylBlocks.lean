module

public import HarmonicMap.SixSphere.SelfCylSplit
public import HarmonicMap.SixSphere.SelfCylUnique
public import HarmonicMap.SixSphere.SelfCylRow

/-!
# Simultaneous decomposition of the round harmonics

III.2A.1 and III.4E.3 of `main.tex`. Choose one angular
expansion in each round degree, shared by every angular projection.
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

variable {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U V : ℝ → 𝓗}

/-- The values of a profile outside the closed height interval are immaterial. -/
theorem self_cyl_congr (h : selfCylProfile e φ U) (he : Set.EqOn V U (Icc (-1 : ℝ) 1)) :
    selfCylProfile e φ V := by
  obtain ⟨f, hf, hφ, hu⟩ := h
  exact ⟨f, hf, hφ, fun t ht => by rw [he ht]; exact hu t ht⟩

private theorem cyl_block {j : ℕ} (hφ : φ ∈ sphericalHarmonic 6 j)
    (h : selfCylProfile e φ U) (i : ℕ) :
    let Q := (sphericalHarmonic 5 i).starProjection
    ∃ p ∈ sphericalHarmonic 6 j, selfCylProfile e p (fun z => Q (U z)) ∧
      selfCylProfile e (φ - p) (fun z => U z - Q (U z)) ∧
      ⟪φ - p, p⟫ = 0 ∧ ‖φ‖ ^ 2 = ‖p‖ ^ 2 + ‖φ - p‖ ^ 2 ∧ (j < i → p = 0) := by
  intro Q
  obtain ⟨p, hp, W, -, hw, hr, -, ho, hn, hz⟩ := self_cyl_split e i hφ
  have ht : selfCylProfile e p (fun z => Q (U z)) :=
    self_cyl_congr hr fun z h₀ => congrArg Q (self_cyl_unique h hw z h₀)
  exact ⟨p, hp, ht, self_cyl_profile_sub h ht, ho, hn, hz⟩

/-- The orthogonal triangular array indexed first by round degree, then angular degree. -/
theorem self_cyl_blocks (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (φ : 𝓛) :
    let P := fun j => (sphericalHarmonic 6 j).starProjection φ
    let Q := fun i => (sphericalHarmonic 5 i).starProjection
    ∃ (W : ℕ → ℝ → 𝓗) (p : ℕ → ℕ → 𝓛),
      (∀ j, W j ∈ selfCylSpan j ∧ selfCylProfile e (P j) (W j)) ∧
      (∀ j i, p j i ∈ sphericalHarmonic 6 j ∧
        selfCylProfile e (p j i) (fun z => Q i (W j z)) ∧
        selfCylProfile e (P j - p j i) (fun z => W j z - Q i (W j z)) ∧
        ⟪P j - p j i, p j i⟫ = 0 ∧ ‖P j‖ ^ 2 = ‖p j i‖ ^ 2 + ‖P j - p j i‖ ^ 2 ∧
        (j < i → p j i = 0)) ∧
      ∀ j, (∑ i ∈ Finset.range (j + 1), p j i) = P j ∧
        (∑ i ∈ Finset.range (j + 1), ‖p j i‖ ^ 2) = ‖P j‖ ^ 2 ∧
        ∀ i k, i ≠ k → ⟪p j i, p j k⟫ = 0 := by
  intro P Q
  have hm (j : ℕ) : P j ∈ sphericalHarmonic 6 j := Submodule.starProjection_apply_mem _ _
  choose W hw using fun j => self_cyl_restrict e (hm j)
  choose p hp using fun j i => cyl_block (hm j) (hw j).2 i
  refine ⟨W, p, hw, hp, fun j => ?_⟩
  exact self_cyl_row (hw j).2 (hw j).1 (p j) fun i => (hp j i).2.1

end HarmonicMap
