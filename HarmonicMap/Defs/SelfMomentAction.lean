module

public import HarmonicMap.Defs.SelfMomentPair

/-!
# The skew multiplier together with its scalar part

III.3E.5, `main.tex` lines 13373–13394. Combine the gap term
and the term with 8t before bounding either of them. The last
row has only the scalar part.
-/

open MeasureTheory Finset

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Action of g(Ztᵀ − tZᵀ) + 8(Z·t)I on seven target components. -/
noncomputable def selfMomentAction (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (g : ℝ) (t : Fin 6 → ℝ) (U : Fin 7 → 𝓛) : Fin 7 → 𝓛 :=
  let A := fun r => ∑ i, (8 * t i) • sphereMul 6 (e i.castSucc) (U r)
  let p := ∑ i : Fin 6, t i • U i.castSucc
  let q := ∑ i : Fin 6, sphereMul 6 (e i.castSucc) (U i.castSucc)
  Fin.lastCases (A (Fin.last 6)) fun i =>
    g • (sphereMul 6 (e i.castSucc) p - t i • q) + A i.castSucc

end HarmonicMap
