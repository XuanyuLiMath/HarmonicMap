module

public import HarmonicMap.Defs.SelfHD

/-!
# Terms retained after the high angular comparison

III.5B–5H of `main.tex`. The parity flag refers to the round parity
of the cubic. The linear term from the matched spread is kept separately.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The angular constant, degrees one and two, and their signed interactions.
The degree-three contribution is included with degree one. -/
noncomputable def selfHDLow (F D : 𝔽 → 𝔽) (t : ℝ) (b v : 𝔽) (p : ℝ) (T : 𝕄)
    (odd : Bool) : ℝ :=
  let P := selfHDPair F D t b v
  selfHDMean F D t + selfHDOne F D t T odd + selfHDTwo F D t p + selfHDMixed F t T +
    (P 0 + P 1 + P 2)

end HarmonicMap
