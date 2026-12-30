module

public import HarmonicMap.Defs.HarmonicLadder
public import HarmonicMap.Defs.Harmonics

/-!
# An edge of the opposite-parity moment

III.3E.1, `main.tex` lines 13107–13133. The first six target
coordinates give the contractions against Z. P j c is the degree-j
projection of the component in the target direction c.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The skew and scalar contributions from one degree pair in (M.1). -/
noncomputable def selfMomentEdge (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (P : ℕ → 𝔼 → 𝓛) (t d : 𝔼) (i j : ℕ) : ℝ :=
  let gap := sphericalEigenvalue 6 i - sphericalEigenvalue 6 j
  let b := (sphericalEigenvalue 6 i + sphericalEigenvalue 6 j - 20) / 2
  ∑ k : Fin 6,
    (gap * (⟪sphereMul 6 (e k.castSucc) (P i t), P j (f k.castSucc)⟫ -
      ⟪sphereMul 6 (e k.castSucc) (P i (f k.castSucc)), P j t⟫) +
    (8 * ⟪t, f k.castSucc⟫ + b * ⟪d, f k.castSucc⟫) *
      ∑ r, ⟪sphereMul 6 (e k.castSucc) (P i (f r)), P j (f r)⟫)

end HarmonicMap
