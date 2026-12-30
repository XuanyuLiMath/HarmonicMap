module

public import HarmonicMap.Defs.SelfEven

/-!
# Zonal and trace-free strong components of a quadratic

III.3C.4, `main.tex` lines 12620–12639. For each target coordinate,
the matrix of the reflection-even component is the sum of a multiple
of diag(-1,-1,-1,-1,-1,-1,6) and the trace-free strong matrix.
-/

open MeasureTheory Finset

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Zonal amplitude divided by √42, so the seventh diagonal entry is six times this. -/
noncomputable def selfEvenAxis (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (r : Fin 7) : ℝ :=
  selfEvenEntry e (V r) (Fin.last 6) (Fin.last 6) / 6

/-- The strong matrix after removing the zonal amplitude. -/
noncomputable def selfEvenCore (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (V : Fin 7 → 𝓛) (r : Fin 7) (i j : Fin 6) : ℝ :=
  selfEvenEntry e (V r) i.castSucc j.castSucc + if i = j then selfEvenAxis e V r else 0

/-- Squared norm of the diagonal entries of the strong matrices. -/
noncomputable def selfEvenDiagSq (F : Fin 7 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ r, ∑ i, F r i i ^ 2

/-- Squared norm of the off-diagonal entries, counting both orders. -/
noncomputable def selfEvenOffSq (F : Fin 7 → Fin 6 → Fin 6 → ℝ) : ℝ :=
  ∑ r, ∑ i, ∑ j ∈ univ.erase i, F r i j ^ 2

end HarmonicMap
