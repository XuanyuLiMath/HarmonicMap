module

public import HarmonicMap.SixSphere.SelfAKCubic
public import HarmonicMap.Defs.SelfAK
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Price of the projected multiplier

III.5G.1 of `main.tex`. The angular estimate of III.5A.1 pays for the
entire projected multiplier at the smaller eigenvalue of the cubic
quadratic form.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓛" => Lp ℝ 2 σ

/-- The first coefficient of (EC2), including the case of zero spread. -/
theorem self_ec_product (T S N : 𝕄) (ht : Tᵀ = T) (ht₀ : T.trace = 0)
    (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    (h : ℝ) {p : ℝ} (hp : ‖T‖ ≤ 7.114 * p) :
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    (∫ w, ‖selfAKProduct T P w‖ ^ 2 ∂σ) / 100 ≤ 0.684 * p ^ 2 * ‖P‖ ^ 2 := by
  intro P
  have h₁ : (∫ w, ‖selfAKProduct T P w‖ ^ 2 ∂σ) ≤ 1.35 * ‖T‖ ^ 2 * ‖P‖ ^ 2 :=
    (self_ak_cubic T S N T ht ht₀ hs hs₀ hn ht ht₀ h 0).1
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2)
    (sq_nonneg ‖P‖)
  linarith only [h₁, h₂, mul_nonneg (sq_nonneg p) (sq_nonneg ‖P‖)]

end HarmonicMap
