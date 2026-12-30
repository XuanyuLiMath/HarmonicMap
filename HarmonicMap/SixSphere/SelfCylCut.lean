module

public import HarmonicMap.SixSphere.SelfCylSplit
import HarmonicMap.SixSphere.SelfCylLinear
import HarmonicMap.Analysis.BandOperator

/-!
# Removing finitely many round components

III.2A.1 and III.4E.3 of `main.tex`. If the removed components have
zero projection onto an angular subspace at every height, the remaining
profile has the original projection there.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Subtract a finite sum while preserving the prescribed angular projection. -/
theorem self_cyl_cut {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) (K : Submodule ℝ 𝓗) [K.HasOrthogonalProjection]
    (g : ℕ → 𝓛) (W : ℕ → ℝ → 𝓗) (hg : ∀ j, selfCylProfile e (g j) (W j))
    (hz : ∀ j t, K.starProjection (W j t) = 0) (N : Finset ℕ) :
    ∃ Y : ℝ → 𝓗, selfCylProfile e (φ - ∑ j ∈ N, g j) Y ∧
      ∀ t, K.starProjection (Y t) = K.starProjection (U t) := by
  refine ⟨U - ∑ j ∈ N, W j,
    self_cyl_profile_sub h (self_cyl_profile_sum N g W fun j _ => hg j), fun t => ?_⟩
  simp only [Pi.sub_apply, Finset.sum_apply, map_sub, map_sum, hz, Finset.sum_const_zero, sub_zero]

/-- Orthogonality to the remainder can be checked in the degree of the removed component. -/
theorem self_cyl_cut_orthogonal {φ g : 𝓛} {j : ℕ} (hg : g ∈ sphericalHarmonic 6 j)
    (ho : ⟪g, (sphericalHarmonic 6 j).starProjection φ - g⟫ = 0) :
    ⟪g, φ - g⟫ = 0 := by
  simpa only [inner_sub_right, inner_starProjection_of_mem hg] using ho

end HarmonicMap
