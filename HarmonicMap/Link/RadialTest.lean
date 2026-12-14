module

public import HarmonicMap.Defs.RadialTest
public import HarmonicMap.Defs.TangentMap
public import HarmonicMap.Defs.Link

/-!
# Admissibility of the separated test field

For a degree-0 homogeneous `U` and a link variation `W` along `U`, the separated field
`sepTestField η W` is an admissible test field for the stability of `U` whenever `η` is smooth,
compactly supported and vanishes near `0`.
-/

open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- The separated test field is an admissible variation of a degree-0 homogeneous map. -/
theorem sepTestField_isAdmissibleVariation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {U W : E → F} (hUhom : ∀ c : ℝ, 0 < c → ∀ x, U (c • x) = U x) (hW : IsLinkVariation U W)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) :
    IsAdmissibleVariation U (sepTestField η W) := by
  sorry

end HarmonicMap
