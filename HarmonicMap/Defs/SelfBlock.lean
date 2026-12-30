module

public import HarmonicMap.Defs.SelfTransverse

/-!
# The three coordinates of a transverse block

III.2C.3, `main.tex` lines 11380–11442. In each transverse degree,
store the raising, tangential and lowering coordinates in this order.
Their values are primitive scalar harmonics, so the same matrix acts
on every direction inside the primitive space.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Admissible primitive coordinates. Absent coordinates are zero, including
the middle coordinate on the zero chain. -/
def selfBlockValid (a : 𝔽) (i p : ℕ) (x : Fin 3 → 𝓛) : Prop :=
  (∀ j, x j ∈ selfChainBase a p) ∧
    (i + 1 < p → x 0 = 0) ∧ (i < p → x 1 = 0) ∧
    (p = 0 → x 1 = 0) ∧ (i ≤ p → x 2 = 0)

/-- Contribution of a transverse degree to the vector harmonic. -/
noncomputable def selfBlockField (a : 𝔽) (i p : ℕ) (x : Fin 3 → 𝓛) : Fin 6 → 𝓛 :=
  selfChainRaise a i p (x 0) + selfChainTangent a i p (x 1) + selfChainLower a i p (x 2)

/-- Squared mass in the three coordinates. -/
noncomputable def selfBlockMass {E : Type*} [NormedAddCommGroup E] (x : Fin 3 → E) : ℝ :=
  ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2

/-- The bilinear form of (TM) in a real inner product space, ordered by input column. -/
noncomputable def selfBlockForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i p : ℕ) (w d e : ℝ) (x y : Fin 3 → E) : ℝ :=
  selfModeU i * selfTransverseA (i + 1) p * (w + d) * ⟪x 0, y 0⟫ +
    -(selfModeU i * selfTransverseN (i + 1) p) / ((i : ℝ) + 1) *
      (w - (i + 1) * d) * ⟪x 0, y 1⟫ +
    2 * selfModeU i * selfTransverseL (i + 1) p / (((i : ℝ) + 1) * (i + 2)) *
      (w + ((i : ℝ) + 1) * (i + 2) / 2 * d + ((i : ℝ) + 3) * (i + 4) / 2 * e) *
        ⟪x 0, y 2⟫ +
    selfChainWeight i p * Real.sqrt (((i : ℝ) + 2) * (i + 3) / ((i + 1) * (i + 4))) *
      w * ⟪x 1, y 1⟫ +
    selfModeV (i + 1) * selfTransverseN i p / ((i : ℝ) + 4) *
      (w + (i + 4) * e) * ⟪x 1, y 2⟫ +
    selfModeV (i + 1) * selfTransverseL i p * (w + e) * ⟪x 2, y 2⟫

end HarmonicMap
