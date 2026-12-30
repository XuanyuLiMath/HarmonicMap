module

public import HarmonicMap.Defs.CurrentOperator

/-!
# Adjacent angular interactions on the five-sphere

III.2C.1 and III.2C.3, `main.tex` lines 11214–11248 and 11336–11444.
The vector harmonics are arrays of six real L² classes. Pairings are
defined on all arrays so projections can be applied separately.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Contraction with the position vector on the angular sphere. -/
noncomputable def selfModeContract (b : Fin 6 → 𝓛) : 𝓛 :=
  ∑ k, sphereMul 5 (EuclideanSpace.single k 1) (b k)

/-- The component in a fixed ambient direction. -/
noncomputable def selfModeAxis (a : 𝔽) (b : Fin 6 → 𝓛) : 𝓛 :=
  ∑ k, a k • b k

/-- Pairing of the vector coefficient a with T₁. -/
noncomputable def selfModeProduct (a : 𝔽) (b c : Fin 6 → 𝓛) : ℝ :=
  ∑ k, ⟪sphereMul 5 a (b k), c k⟫

/-- The form of the operator 𝒯 between adjacent angular degrees. -/
noncomputable def selfModeInteraction (w d e : 𝔽) (b c : Fin 6 → 𝓛) : ℝ :=
  selfModeProduct w b c + ⟪selfModeContract b, selfModeAxis d c⟫ +
    ⟪selfModeContract c, selfModeAxis e b⟫

/-- The raising contraction factor uᵢ. -/
noncomputable def selfModeU (i : ℕ) : ℝ :=
  Real.sqrt (((i : ℝ) + 1) / (2 * i + 6))

/-- The lowering contraction factor vᵢ, used only at positive vector degrees. -/
noncomputable def selfModeV (i : ℕ) : ℝ :=
  Real.sqrt (((i : ℝ) + 3) / (2 * i + 2))

/-- The scalar embedding at vector degree i with contraction factor r. -/
noncomputable def selfModeEmbed (i : ℕ) (r : ℝ) (φ : 𝓛) : Fin 6 → 𝓛 :=
  fun k => r⁻¹ • degreeStep 5 i k φ

/-- A scalar harmonic multiplied by a constant vector. -/
noncomputable def selfModeAxial (a : 𝔽) (φ : 𝓛) : Fin 6 → 𝓛 :=
  fun k => a k • φ

end HarmonicMap
