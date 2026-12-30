module

public import HarmonicMap.Defs.SelfChain
public import HarmonicMap.Defs.SelfMode

/-!
# Vector coordinates along a transverse chain

III.2C.3, `main.tex` lines 11380–11444. At vector degree i the three
components use scalar degrees i + 1, i, i − 1. A missing lowering
component and a zero normalized residual are represented by zero.
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Raising coefficient of a unit axial field on the scalar chain. -/
noncomputable def selfTransverseA (i p : ℕ) : ℝ :=
  selfChainWeight i p / selfModeU i

/-- Tangential coefficient of a unit axial field on the scalar chain. -/
noncomputable def selfTransverseN (i p : ℕ) : ℝ :=
  Real.sqrt ((p : ℝ) * (p + 3) / (((i : ℝ) + 1) * (i + 3)))

/-- Lowering coefficient, written without truncated subtraction. -/
noncomputable def selfTransverseL (i p : ℕ) : ℝ :=
  Real.sqrt ((((i : ℝ) - p) * (i + 3 + p)) / ((2 * i + 2) * (2 * i + 4))) / selfModeV i

/-- Raising vector at degree i. This includes the boundary label p = i + 1. -/
noncomputable def selfChainRaise (a : 𝔽) (i p : ℕ) (x : 𝓛) : Fin 6 → 𝓛 :=
  selfModeEmbed i (selfModeU i) (selfChainLift a p (i + 1) x)

/-- Lowering vector at degree i, present only when p < i. -/
noncomputable def selfChainLower (a : 𝔽) (i p : ℕ) (x : 𝓛) : Fin 6 → 𝓛 :=
  if p < i then selfModeEmbed i (selfModeV i) (selfChainLift a p (i - 1) x) else 0

/-- The residual after both projections of the axial field. -/
noncomputable def selfChainResidual (a : 𝔽) (i p : ℕ) (x : 𝓛) : Fin 6 → 𝓛 :=
  selfModeAxial a (selfChainLift a p i x) -
    (selfTransverseA i p • selfChainRaise a i p x + selfTransverseL i p • selfChainLower a i p x)

/-- Normalized tangential coordinate. When p = 0 its weight is zero. -/
noncomputable def selfChainTangent (a : 𝔽) (i p : ℕ) (x : 𝓛) : Fin 6 → 𝓛 :=
  (selfTransverseN i p)⁻¹ • selfChainResidual a i p x

end HarmonicMap
