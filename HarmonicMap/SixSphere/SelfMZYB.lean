module

public import HarmonicMap.SixSphere.SelfMZSubtract
public import HarmonicMap.SixSphere.SelfMYBoundYB
public import HarmonicMap.SixSphere.SelfMYBoundHB
import Mathlib.Tactic.Linarith

/-!
# The signed scalar lowering entry on b

III.7B.2 of `main.tex`. Retain its trace dependence in the
tail bound and use the uniform height bound only for the low coefficients.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The b row of the scalar lowering source after (7B.1). -/
theorem self_mz_yb (a : 𝔼) (ha : ‖a‖ = 1) {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 0.0203) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let k := Real.sqrt 5 / 6
    let F := fun t => selfMYRadial selfMYYB k t - h * selfMYRadial selfMYHB k t
    selfMYTable ν F (-2.505) (-2.443) 19.97 20.6 (-4.35) (-4.25) (h * 0.00128) := by
  intro ν k F
  have hf : Continuous (selfMYRadial selfMYYB k) := by
    unfold selfMYRadial selfMYYB
    fun_prop
  have hg : Continuous (selfMYRadial selfMYHB k) := by
    unfold selfMYRadial selfMYHB
    fun_prop
  obtain ⟨⟨a₀, b₀⟩, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩, hu⟩ := self_my_yb a ha
  obtain ⟨⟨c₀, d₀⟩, ⟨c₁, d₁⟩, ⟨c₂, d₂⟩, hv⟩ := self_my_hb a ha
  obtain ⟨hc, ht⟩ := self_mz_subtract a ha hf hg hh (by norm_num : (0 : ℝ) ≤ 0.00128) hu hv
  refine ⟨?_, ?_, ?_, ht⟩
  · rw [hc]
    constructor
    · linarith only [a₀, hh, hh', mul_le_mul_of_nonneg_left d₀ hh]
    · linarith only [b₀, hh, hh', mul_le_mul_of_nonneg_left c₀ hh]
  · rw [hc]
    constructor
    · linarith only [a₁, hh, hh', mul_le_mul_of_nonneg_left d₁ hh]
    · linarith only [b₁, hh, hh', mul_le_mul_of_nonneg_left c₁ hh]
  · rw [hc]
    constructor
    · linarith only [a₂, hh, hh', mul_le_mul_of_nonneg_left d₂ hh]
    · linarith only [b₂, hh, hh', mul_le_mul_of_nonneg_left c₂ hh]

end HarmonicMap
