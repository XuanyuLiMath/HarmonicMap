module

public import HarmonicMap.SixSphere.SelfNDChord
public import HarmonicMap.Defs.SelfNC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The cost of the lowering column

III.7B.3 of `main.tex`. Apply three reciprocal chords. The
reserve on the tail has a constant denominator.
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

/-- Summed lowering coefficients, with the saving on X². -/
theorem self_nd_y {p q X V : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 0.70)
    (hx : 0 ≤ X) (hv : 0 ≤ V) :
    selfNCY p q X V ≤
      (1.437 + 0.376 * p + 0.50294 * p ^ 2) * X ^ 2 +
      (0.540 + 2.685 * p + 3.00407 * p ^ 2) * X * V +
      (1.307 + 4.852 * p + 4.50532 * p ^ 2) * V ^ 2 -
      q * (0.288 + 0.073 * p + 0.09626 * p ^ 2) * X ^ 2 := by
  have h₁ := self_nd_chord hq hq' 30.3 6.7
    ((2.51 + 7.78 * p) * X) ((12.58 + 23.36 * p) * V)
    (by norm_num) (by norm_num) (by positivity) (by positivity)
  have h₂ := self_nd_chord hq hq' 81 18.6
    ((20.6 + 0.21 * p) * X) ((0.14 + 0.70 * p) * V)
    (by norm_num) (by norm_num) (by positivity) (by positivity)
  have h₃ := self_nd_chord hq hq' 63 20
    ((4.35 + 0.77 * p) * X) ((0.024 + 0.36 * p) * V)
    (by norm_num) (by norm_num) (by positivity) (by positivity)
  unfold selfNCY selfNCColumn
  refine le_trans (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) le_rfl) ?_
  norm_num
  have h := mul_nonneg hx hv
  have hx' := sq_nonneg X
  have hv' := sq_nonneg V
  have hq₀ := mul_nonneg hq hx'
  have hp' := sq_nonneg p
  linarith only [h, hx', hv', hq₀,
    mul_nonneg hp hx', mul_nonneg hp h, mul_nonneg hp hv', mul_nonneg hp hq₀,
    mul_nonneg hp' hx', mul_nonneg hp' h, mul_nonneg hp' hv', mul_nonneg hp' hq₀]

end HarmonicMap
