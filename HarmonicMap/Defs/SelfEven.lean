module

public import HarmonicMap.Defs.DirStep
public import HarmonicMap.Defs.SelfRE

/-!
# The normalized matrix of a quadratic

III.3A.1 and III.3C.2, `main.tex` lines 11807–11834 and 12469–12533.
A trace-free quadratic with matrix T acts by √(63/2) times its
quadratic form. The same factor in the second moment recovers T.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- The normalized second moments in the source frame. -/
noncomputable def selfEvenEntry (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (φ : 𝓛)
    (i j : Fin 7) : ℝ :=
  Real.sqrt (63 / 2) * ∫ ξ, ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e j⟫ * φ ξ ∂μ

end HarmonicMap
