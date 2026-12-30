module

public import HarmonicMap.SixSphere.SelfNBMap
import Mathlib.Tactic.Abel

/-!
# The two parts of the lowering column

III.7B.3 of `main.tex`. Add the signed moments before taking the
norm. This preserves the dependence on the first six diagonal entries.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Linear combination of the lowering profiles y and d in (EV9). -/
theorem self_nb_add (a : 𝔼) (ha : ‖a‖ = 1) {x y : ℝ → 𝔽}
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (L : 𝔽 →L[ℝ] 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let z := fun t => x t + L (y t)
    (∀ j, selfLLCoeff ν z j = selfLLCoeff ν x j + L (selfLLCoeff ν y j)) ∧
    (∀ t, selfLRTail ν z t = selfLRTail ν x t + L (selfLRTail ν y t)) ∧
    ∀ q : ℝ, selfLLCoeff ν z 0 - q • selfLLCoeff ν z 2 =
      selfLLCoeff ν x 0 - q • selfLLCoeff ν x 2 +
        L (selfLLCoeff ν y 0 - q • selfLLCoeff ν y 2) := by
  intro ν z
  obtain ⟨h, -, -⟩ := self_nb_map a ha hy L
  have hc (j : ℕ) : selfLLCoeff ν z j = selfLLCoeff ν x j + L (selfLLCoeff ν y j) := by
    have h₁ := self_xo_integrable a ha ((self_zonal_continuous j).continuousOn.smul hx)
    have h₂ := self_xo_integrable a ha ((self_zonal_continuous j).continuousOn.smul
      (L.continuous.comp_continuousOn hy))
    rw [← h]
    simp only [selfLLCoeff, z, smul_add]
    exact integral_add h₁ h₂
  refine ⟨hc, fun t => ?_, fun q => ?_⟩
  · simp only [selfLRTail, selfLRPoly, hc, map_add, map_smul, map_sub, smul_add, z]
    abel
  · rw [hc, hc, smul_add, map_sub, map_smul]
    abel

end HarmonicMap
