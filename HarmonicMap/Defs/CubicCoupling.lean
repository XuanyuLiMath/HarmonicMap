module

public import HarmonicMap.Defs.SixSphereHarmonics

/-!
# The cubic coupling `Y_ij` and the row cost of the square completion

`main.tex` lines 2998–3125 (the third-harmonic estimate (E.TC)).

* `cubicEntry u e i j = ∫ ξ_i ξ_j² ⟨u₃, A e_i⟩` is the paper's `α_i z_{ij}` (`main.tex` line 3066),
  the only quantity through which the cubic tensor `z` of the paper enters the estimate.
* `rowCost x F l` is the cost of the completion of the square in (E.TC) with row multipliers `F` and
  shift parameter `l`; for the choice `F = 1`, `l = A_*` it equals
  `49 d [(1 - A_*) - (3 - 2 A_*)² H_* / 3]` (`main.tex` lines 3086–3094).
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `Y_ij = ∫ ξ_i ξ_j² ⟨u₃, A e_i⟩`, the paper's `α_i z_{ij}` (`main.tex` line 3066). -/
noncomputable def cubicEntry {k : ℕ} (u : (𝔼 6) → 𝔼 k)
    (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)) (i j : Fin 7) : ℝ :=
  ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * ⟪(ξ : 𝔼 6), e j⟫ ^ 2
      * ⟪harmonicPart u 3 ξ, firstHarmonic u (e i)⟫ ∂(sphereMeasure (𝔼 6))

/-- The cost of the square completion in (E.TC) with row multipliers `F` and shift parameter `l`
(`main.tex` lines 3086–3094). -/
noncomputable def rowCost (x : Fin 7 → ℝ) (F : Fin 7 → Fin 7 → ℝ) (l : ℝ) : ℝ :=
  2 / 3 * l ^ 2 * ∑ i, x i ^ 2
    + ∑ i, ∑ j, x i * ((x i - x j) * F i j - l * x i) ^ 2 / (x i + 2 * x j)

end HarmonicMap
