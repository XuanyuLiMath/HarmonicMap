module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The normalized measure on the unit sphere

Project convention (`main.tex` `pr:link`, line ~244: "we normalize the area of `S^d` to one"):
integrals over `S^d` use the normalized surface measure. We build it from Mathlib's polar-coordinate
measure `MeasureTheory.Measure.toSphere` (`Mathlib/MeasureTheory/Constructions/HaarToSphere.lean`),
which satisfies `volume ≃ volume.toSphere ⊗ r^(dim E - 1) dr` under `homeomorphUnitSphereProd`
(`MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`).
-/

open MeasureTheory Metric

@[expose] public section

namespace HarmonicMap

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E]

/-- The normalized surface measure on the unit sphere of `E`: Mathlib's `volume.toSphere`
divided by its total mass. For `E` nontrivial with its canonical (Lebesgue) volume, that mass is
`dim E * volume (ball 0 1)`, positive and finite, so the result has total mass `1`; for an
arbitrary `[MeasureSpace E]` with total mass `0` or `∞` it is the zero measure. -/
noncomputable def sphereMeasure : Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere

end HarmonicMap
