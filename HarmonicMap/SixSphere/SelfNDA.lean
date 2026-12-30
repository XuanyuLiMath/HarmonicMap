module

public import HarmonicMap.SixSphere.SelfNDChord
public import HarmonicMap.Defs.SelfNC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The cost of the raising column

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

/-- Summed raising coefficients, with the saving on X². -/
theorem self_nd_a {q X V : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.70)
    (hx : 0 ≤ X) (hv : 0 ≤ V) :
    selfNCA q X V ≤
      462.588 * X ^ 2 + 762.399 * X * V + 383.171 * V ^ 2 - 59.433 * q * X ^ 2 := by
  have h₁ := self_nd_chord hq hq' 32 4
    (214 * X) (221 * V)
    (by norm_num) (by norm_num) (by positivity) (by positivity)
  have h₂ := self_nd_chord hq hq' 76 14.99
    (176 * X) (18.2 * V)
    (by norm_num) (by norm_num) (by positivity) (by positivity)
  have h₃ := self_nd_chord hq hq' 49 15.8
    (22 * X) (7.9 * V)
    (by norm_num) (by norm_num) (by positivity) (by positivity)
  unfold selfNCA selfNCColumn
  refine le_trans (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) le_rfl) ?_
  norm_num
  have h := mul_nonneg hx hv
  have hx' := sq_nonneg X
  have hv' := sq_nonneg V
  have hq₀ := mul_nonneg hq hx'
  linarith only [h, hx', hv', hq₀]

end HarmonicMap
