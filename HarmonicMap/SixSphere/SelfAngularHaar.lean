module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary

/-!
# Averaging over the angular orthogonal group

III.2A.1, `main.tex` lines 10425–10445. The orthogonal operators
on the six angular coordinates form a compact group. Normalize Haar
measure on the whole group and apply inversion for right invariance.
-/

open MeasureTheory Metric TopologicalSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓖" => unitary (𝔽 →L[ℝ] 𝔽)

/-- The angular orthogonal group is a closed subset of the operator unit sphere. -/
theorem self_angular_group_compact : CompactSpace 𝓖 := by
  have h : IsCompact (𝓖 : Set (𝔽 →L[ℝ] 𝔽)) := by
    refine (isCompact_sphere (0 : 𝔽 →L[ℝ] 𝔽) 1).of_isClosed_subset isClosed_unitary ?_
    intro A hA
    exact mem_sphere_zero_iff_norm.mpr (CStarRing.norm_of_mem_unitary hA)
  exact isCompact_iff_compactSpace.mp h

/-- A right-invariant probability measure for angular averaging. -/
theorem self_angular_haar :
    ∃ ν : Measure 𝓖, IsProbabilityMeasure ν ∧ Measure.IsMulRightInvariant ν := by
  let := self_angular_group_compact
  let K : PositiveCompacts 𝓖 := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  refine ⟨(Measure.haarMeasure K).inv, ⟨?_⟩, inferInstance⟩
  rw [Measure.inv_def, Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ]
  exact Measure.haarMeasure_self (K₀ := K)

end HarmonicMap
