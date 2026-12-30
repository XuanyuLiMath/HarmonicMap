module

public import HarmonicMap.SixSphere.SelfMultiplierBounds
import HarmonicMap.Sphere.CurrentOperator

/-!
# Orthogonality outside the quadratic multiplier band

III.4E.1, `main.tex` lines 15108–15155. Parseval reduces the pairing with an
arbitrary remainder to pairings with its angular projections. Only the input
degree and its neighbors at distance two can contribute.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- A remainder with no components in the coupled degrees pairs to zero. -/
theorem self_wj_band (T : 𝕄) (i : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 i)
    (R : 𝓛) (hr : ∀ j, i = j ∨ i + 2 = j ∨ j + 2 = i →
      (sphericalHarmonic 5 j).starProjection R = 0) :
    (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * R η ∂σ) = 0 := by
  have hf := self_multiplier_memLp T φ
  rw [← inner_eq_integral_of_aeeq _ R hf.coeFn_toLp Filter.EventuallyEq.rfl]
  apply (hasSum_inner_starProjection (d := 5) (hf.toLp _) R).unique
  refine hasSum_zero.congr_fun fun j => ?_
  by_cases hj : i = j ∨ i + 2 = j ∨ j + 2 = i
  · rw [hr j hj, inner_zero_right]
  have hp : (sphericalHarmonic 5 j).starProjection R ∈ sphericalHarmonic 5 j :=
    Submodule.starProjection_apply_mem _ _
  rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hp,
    inner_eq_integral_of_aeeq _ _ hf.coeFn_toLp Filter.EventuallyEq.rfl]
  exact self_multiplier_gap T hφ hp (fun h => hj (.inl h))
    (fun h => hj (.inr (.inl h))) (fun h => hj (.inr (.inr h)))

end HarmonicMap
