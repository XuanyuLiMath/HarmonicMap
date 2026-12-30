module

public import HarmonicMap.SixSphere.SelfNDChord
public import HarmonicMap.Defs.SelfNC
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The cost of the tangential column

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

/-- Summed tangential coefficients, with the saving on X². -/
theorem self_nd_n {q X V : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.70)
    (hx : 0 ≤ X) (hv : 0 ≤ V) :
    selfNCN q X V ≤
      60.960 * X ^ 2 + 320.620 * X * V + 484.793 * V ^ 2 - 5.502 * q * X ^ 2 := by
  have h₁ := self_nd_chord hq hq' 48 4
    (100 * X) (305 * V)
    (by norm_num) (by norm_num) (by positivity) (by positivity)
  have h₂ := self_nd_chord hq hq' 88 14.99
    (48.3 * X) (6.5 * V)
    (by norm_num) (by norm_num) (by positivity) (by positivity)
  have h₃ := self_nd_chord hq hq' 55 15.8
    (19 * X) (6 * V)
    (by norm_num) (by norm_num) (by positivity) (by positivity)
  unfold selfNCN selfNCColumn
  refine le_trans (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) le_rfl) ?_
  norm_num
  have h := mul_nonneg hx hv
  have hx' := sq_nonneg X
  have hv' := sq_nonneg V
  have hq₀ := mul_nonneg hq hx'
  linarith only [h, hx', hv', hq₀]

end HarmonicMap
