module

public import HarmonicMap.Defs.SelfMode
import HarmonicMap.SixSphere.SelfModeFields
import HarmonicMap.SixSphere.SelfModeZero

/-!
# Tangential components at the endpoint

III.2C.3, `main.tex` lines 11336–11439. Allow degree zero in the
adjacent formulas by using the zero field for its absent tangential
component.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



/-- A tangential harmonic has a smooth eigenfield representative in every degree. -/
theorem self_mode_tangent_component (i : ℕ) {b : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 i) (ht : selfModeContract b = 0) :
    ∃ B : 𝔽 → 𝔽, ContDiffOn ℝ ∞ (homExt B) {0}ᶜ ∧
      (∀ k, ⇑(b k) =ᵐ[σ] fun η => B η k) ∧
      ∀ η : 𝕋, currentOperator B η = (1 : ℝ) • B η := by
  cases i with
  | succ i => exact self_mode_tangent_field i hb ht
  | zero =>
    obtain ⟨_, he, h₀, _⟩ := self_mode_zero hb
    have hz : ∑ k, degreeStep 5 1 k (b k) = 0 := he.symm.trans ht
    have heq (k) : b k = 0 := by
      have h := h₀ k
      rw [hz, map_zero, smul_zero] at h
      exact h.symm
    apply self_mode_tangent_field 0 _ ht
    intro k
    rw [heq]
    exact Submodule.zero_mem _

end HarmonicMap
