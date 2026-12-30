module

public import HarmonicMap.Defs.SelfMS
public import HarmonicMap.SixSphere.SelfLSLine
public import HarmonicMap.SixSphere.SelfLAProductLinear
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Separating the variable columns of the source

III.6B.4 of `main.tex`. Only G on the mean and H and A on the quadratic
change when the derivative moves to the other argument.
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

local notation "𝓦" => (ℝ × 𝕄 × 𝕄)

/-- The mean row splits into a fixed part and the G term. -/
theorem self_ms_mean (U M G P : 𝔽) (h : ℝ) (S N : 𝕄) :
    selfLAZeroRow U M G P h S N =
      selfLAZeroRow U M 0 P h S N + selfLAZeroRow 0 0 G P h S N := by
  simp only [selfLAZeroRow, smul_zero, add_zero, zero_add, neg_zero, sub_zero,
    zero_sub, inner_add_left, inner_sub_left, inner_neg_left]
  ring

/-- The quadratic row splits into a fixed part and the H and A terms. -/
theorem self_ms_rows (h : ℝ) (S N : 𝕄) (U M H A : 𝔽) (c : ℝ) :
    selfLSRows h S N U M H A c =
      selfLSRows h S N U M 0 0 c + selfLSRows h S N 0 0 H A c := by
  obtain ⟨L, hl⟩ := self_ls_line
  obtain ⟨P, T, -, -, hp, ht, -⟩ := self_la_product_linear
  simp only [selfLSRows, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · simp only [← hl, ← map_add L]
    apply congrArg L
    simp only [map_add, map_zero, smul_zero]
    module
  · simp only [← hp, ← map_add (P S)]
    apply congrArg (P S)
    module
  · simp only [← ht, map_add, map_sub, map_smul, map_zero]
    module

/-- Pairing the sum of the two source pieces against an arbitrary angular column. -/
theorem self_ms_pair (x y z : 𝓢) : selfLSPair (x + y) z = selfLSPair x z + selfLSPair y z := by
  simpa only [one_smul, one_mul] using self_ls_pair x y z 1

end HarmonicMap
