module

public import HarmonicMap.Defs.SelfMoment

/-!
# Opposite-parity pairings in target coordinates

III.3E.1 and III.3E.4, `main.tex` lines 13107–13133 and
13309–13373. The two vectors have only strong coordinates.
Each input to the pairing has all seven target rows.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Embed a six-vector in the first six directions of the target frame. -/
noncomputable def selfMomentLift (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (t : Fin 6 → ℝ) : 𝔼 :=
  ∑ i, t i • f i.castSucc

/-- Pair an even array with an odd array, using gap dᵢⱼ and scalar coefficient aᵢⱼ. -/
noncomputable def selfMomentPair (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (gap a : ℝ) (t d : Fin 6 → ℝ) (U V : Fin 7 → 𝓛) : ℝ :=
  ∑ i : Fin 6,
    (gap * (∑ j : Fin 6, t j *
      (⟪sphereMul 6 (e i.castSucc) (U j.castSucc), V i.castSucc⟫ -
       ⟪sphereMul 6 (e i.castSucc) (U i.castSucc), V j.castSucc⟫)) +
    (8 * t i + a * d i) * ∑ r, ⟪sphereMul 6 (e i.castSucc) (U r), V r⟫)

end HarmonicMap
