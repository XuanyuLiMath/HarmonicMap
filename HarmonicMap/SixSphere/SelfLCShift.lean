module

public import HarmonicMap.Defs.SelfLB
public import HarmonicMap.SixSphere.SelfAdjacentRadial
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Shifting the derivative on the lowering coordinate

III.6A.5 of `main.tex`, after (EV9). Apply the radial divergence
identity to the linear test of the lowering component.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

/-- For a fixed vector the lowering test is a continuous linear functional on arrays. -/
theorem self_lc_y_map (b : 𝔽) : ∃ Q : 𝓑 →L[ℝ] ℝ, ⇑Q = selfLBY b := by
  let T : Fin 6 → 𝓑 →L[ℝ] 𝓛 := fun k =>
    (degreeStep 5 1 k).comp (ContinuousLinearMap.proj k)
  let L : 𝓑 →L[ℝ] 𝓛 := (selfModeV 2)⁻¹ • ∑ k, T k
  have hl (x : 𝓑) : L x = selfLBLower x := by
    change (selfModeV 2)⁻¹ • (∑ k, T k) x = _
    rw [FunLike.coe_sum, Finset.sum_apply]
    rfl
  refine ⟨(innerSL ℝ (Real.sqrt 6 • selfLALinear b)).comp L, ?_⟩
  funext x
  change ⟪Real.sqrt 6 • selfLALinear b, L x⟫ = _
  rw [hl]
  rfl

/-- The weighted derivative term and its shifted linear test have zero total integral. -/
theorem self_lc_shift (a : 𝔼) (ha : ‖a‖ = 1) (b : 𝔽) {y Y : ℝ → 𝓑}
    (hy : ContinuousOn y (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t => t * (1 - 0.8 * t ^ 2) * selfLBY b (Y t) +
      (1 - 9.4 * t ^ 2 + 7.2 * (t ^ 2) ^ 2) * selfLBY b (y t)
    Integrable F ν ∧ (∫ t, F t ∂ν) = 0 := by
  intro ν F
  obtain ⟨Q, hQ⟩ := self_lc_y_map b
  have hf := Q.continuous.comp_continuousOn hy
  have hg := Q.continuous.comp_continuousOn hY
  have hd (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (Q ∘ y) (Q (Y t) / (1 - t ^ 2)) t := by
    refine (Q.hasFDerivAt.comp_hasDerivAt t (hdy t ht)).congr_deriv ?_
    rw [map_smul, smul_eq_mul, div_eq_inv_mul]
  have he : F = fun t => t * (1 + (-0.8) * t ^ 2) * Q (Y t) +
      ((1 - 7 * t ^ 2) * (1 + (-0.8) * t ^ 2) + 2 * t ^ 2 * (1 - t ^ 2) * (-0.8)) *
        Q (y t) := by
    funext t
    unfold F
    rw [hQ]
    ring
  rw [he]
  exact self_adjacent_radial a ha hf hg hd 1 (-0.8)

end HarmonicMap
