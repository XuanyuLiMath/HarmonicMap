module

public import HarmonicMap.Defs.SelfME
import Mathlib.Tactic.Ring

/-!
# Splitting each of the three linear sources

III.6B.4 of `main.tex`. Complementary fractions recover the
original signed term, including the derivative of the profile.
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

/-- The same fraction acts on a coefficient and its derivative. -/
theorem self_me_split (b v F : 𝔽) (t x y z h : ℝ) (S N : 𝕄) (h' : ℝ) (S' N' : 𝕄) :
    selfLFForm b v F t h S N h' S' N' =
      selfMEForm b v F t x y z h S N h' S' N' +
      selfMEForm b v F t (1 - x) (1 - y) (1 - z) h S N h' S' N' := by
  simp only [selfMEForm, selfLFForm, selfLAZeroRow, map_smul, LinearMap.smul_apply,
    real_inner_smul_right]
  ring

end HarmonicMap
