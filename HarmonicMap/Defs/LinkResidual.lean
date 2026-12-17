module

public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Defs.RoundHarmonics

/-!
# The higher harmonics of a link and their moments

`main.tex` lines 447–467 and 553–647: the part `w = u - ū - A ξ` of a map on the sphere with
harmonics of degree at least two, its components `b · w`, and their moments against the coordinate
`x = ⟨ξ, e⟩`. Nothing is divided by `c`.
-/

open MeasureTheory
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `w = u - ū - A ξ` (`main.tex` line 450). -/
noncomputable def linkResidual (u : E → F) : E → F :=
  fun ξ => u ξ - sphereAverage u - firstHarmonic u ξ

/-- `∫ (b · w)²`, which is `c ρ_i` for `b = b_i` (`main.tex` line 464). -/
noncomputable def residualMass (u : E → F) (b : F) : ℝ :=
  ∫ ξ, ⟪b, linkResidual u ξ⟫ ^ 2 ∂(sphereMeasure E)

/-- `∫ |∇(b · w)|² - λ₂ ∫ (b · w)²` with `λ₂ = 2 (d + 1) = 2 dim E`; by Parseval this is
`c f_i = ∑_{j ≥ 2} (λ_j - λ₂) ‖Π_j (b · w)‖²` for `b = b_i` (`main.tex` line 465). -/
noncomputable def residualExcess (u : E → F) (b : F) : ℝ :=
  (∫ ξ, gradNormSq (homExt fun ζ => ⟪b, linkResidual u ζ⟫) ξ ∂(sphereMeasure E))
    - 2 * (Module.finrank ℝ E : ℝ) * residualMass u b

/-- `∫ x (b · w) ξ`, `x = ⟨ξ, e⟩`. The sum of `dim E · ‖·‖²` over a target basis is `c y`, with
`y = ‖Π₁(x w)‖² / c` (`main.tex` line 558). -/
noncomputable def quadraticMoment (u : E → F) (e : E) (b : F) : E :=
  ∫ ξ, (⟪(ξ : E), e⟫ * ⟪b, linkResidual u ξ⟫) • (ξ : E) ∂(sphereMeasure E)

/-- `∫ x² ⟨ξ, a⟩ (b · w)`, `x = ⟨ξ, e⟩`, the coupling of `v` and `w` (`main.tex` line 636). -/
noncomputable def cubicMoment (u : E → F) (e a : E) (b : F) : ℝ :=
  ∫ ξ, ⟪(ξ : E), e⟫ ^ 2 * (⟪(ξ : E), a⟫ * ⟪b, linkResidual u ξ⟫) ∂(sphereMeasure E)

end HarmonicMap
