module

public import HarmonicMap.Defs.SelfLB
public import HarmonicMap.Defs.SelfLA

/-!
# The three symmetric sources for the quadratic

III.6A.5 of `main.tex`. In (EC5), H includes the linear
derivative placement and L includes the cubic derivative placement.
The lowering test applies the normalization 1/√120.
-/

open MeasureTheory Matrix

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The vector a′ in (EC5). -/
noncomputable def selfLBCoeffA (U M H : 𝔽) (c : ℝ) (L : 𝔽) : 𝔽 :=
  U - H - (5 * Real.sqrt 3)⁻¹ • (c • (U + (20 : ℝ) • M) + (9 : ℝ) • L)

/-- The vector b′ in (EC5). -/
noncomputable def selfLBCoeffB (U M H : 𝔽) (c : ℝ) (L : 𝔽) : 𝔽 :=
  U - (3 : ℝ) • M + (2 : ℝ) • H +
    (Real.sqrt 3)⁻¹ • (c • (U + (5 : ℝ) • M) + (6 : ℝ) • L)

/-- The vector d′ in (EC5), before lowering. -/
noncomputable def selfLBCoeffD (U M H : 𝔽) (c : ℝ) (L : 𝔽) : 𝔽 :=
  U + (12 : ℝ) • M + (7 : ℝ) • H - (3 * Real.sqrt 3) • (c • U + L)

/-- The contribution of a symmetric coefficient to all three components. -/
noncomputable def selfLBSource (S : 𝕄) (U M H : 𝔽) (c : ℝ) (L : 𝔽) (y : 𝓑) : ℝ :=
  selfLBA S (selfLBCoeffA U M H c L) y + selfLBB S (selfLBCoeffB U M H c L) y +
    selfLBL S (selfLBCoeffD U M H c L) y

end HarmonicMap
