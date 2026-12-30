module

public import HarmonicMap.Defs.Sphere
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Angular fields with continuous square-integrable profiles

III.5A.1 and III.5B of `main.tex`. Use angular representatives at each
height separately. The null set may depend on the height.
-/

open MeasureTheory Metric Set

@[expose] public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Each component is continuous in height as an element of the angular L² space. -/
def IsAngularL2Family (F : ℝ → 𝕋 → 𝔽) : Prop :=
  ∀ i : Fin 6, ∃ g : ℝ → Lp ℝ 2 σ, ContinuousOn g (Icc (-1) 1) ∧
    ∀ t ∈ Icc (-1 : ℝ) 1, ⇑(g t) =ᵐ[σ] fun η => F t η i

end HarmonicMap
