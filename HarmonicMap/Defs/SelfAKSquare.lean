module

public import HarmonicMap.Defs.SelfAK

/-!
# The two cubic terms in (5A.2)

III.5A.1 of `main.tex`. B is the cubic of the strong field and P
the projected multiplier product. The matrices X and Y are their
respective lowering projections. The added shift a times the lowering
cubic of W only affects the component of weight 150.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The part of the cubic energy used for square completion, including the pairing. -/
noncomputable def selfAKCubicEnergy (B P : 𝕋 → 𝔽) (X W : 𝕄) (a : ℝ) : ℝ :=
  ∫ η : 𝕋, 150 * ‖selfAKLower X η‖ ^ 2 + 100 * ‖B η - selfAKLower X η‖ ^ 2 +
    2 * ⟪P η + a • selfAKLower W η, B η⟫ ∂σ

/-- The shifted square on the lowering space. -/
noncomputable def selfAKLowerSquare (X Y W : 𝕄) (a : ℝ) : ℝ :=
  ∫ η : 𝕋, 150 * ‖selfAKLower X η +
    (150 : ℝ)⁻¹ • (selfAKLower Y η + a • selfAKLower W η)‖ ^ 2 ∂σ

/-- The shifted square on the orthogonal complement. -/
noncomputable def selfAKComplementSquare (B P : 𝕋 → 𝔽) (X Y : 𝕄) : ℝ :=
  ∫ η : 𝕋, 100 * ‖B η - selfAKLower X η +
    (100 : ℝ)⁻¹ • (P η - selfAKLower Y η)‖ ^ 2 ∂σ

end HarmonicMap
