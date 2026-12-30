module

public import HarmonicMap.SixSphere.SelfMultiplierEqual
public import HarmonicMap.SixSphere.SelfMultiplierJump
public import HarmonicMap.SixSphere.SelfMultiplierPair
public import HarmonicMap.SixSphere.SelfMultiplierNorm
import Mathlib.Tactic.Positivity

/-!
# Vanishing entries of the quadratic multiplier

III.2C.2 (2C.3), `main.tex` lines 11285–11334. Multiplication by a trace-free quadratic form maps
degree `i` into the degrees `i - 2`, `i` and `i + 2`.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- No other pair of angular degrees is coupled by the quadratic multiplier. -/
theorem self_multiplier_gap (T : 𝕄) {i j : ℕ} {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) (hψ : ψ ∈ sphericalHarmonic 5 j)
    (h₀ : i ≠ j) (h₁ : i + 2 ≠ j) (h₂ : j + 2 ≠ i) :
    (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * φ η * ψ η ∂σ) = 0 := by
  rcases lt_or_gt_of_ne h₀ with h | h
  · by_cases he : j = i + 1
    · subst j
      exact self_multiplier_pair_one T i hφ hψ
    exact self_multiplier_pair_gap T hφ hψ (by omega)
  have he : (∫ η : 𝕋, ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ * ψ η * φ η ∂σ) = 0 := by
    by_cases he : i = j + 1
    · subst i
      exact self_multiplier_pair_one T j hψ hφ
    exact self_multiplier_pair_gap T hψ hφ (by omega)
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)) he
  exact mul_right_comm _ _ _

end HarmonicMap
