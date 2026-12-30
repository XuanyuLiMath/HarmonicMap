module

public import HarmonicMap.SixSphere.SelfLSLine
public import HarmonicMap.SixSphere.SelfLSOrthogonal
import Mathlib.Tactic.Ring

/-!
# The two angular sources as signed pairings

III.6B.3 of `main.tex`. The tangential tests see only the
tangential component of the quadratic. The lowering column
uses the same normalized coordinate in all three rows.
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

/-- The fixed source paired with the quadratic is exactly (EV9). -/
theorem self_ls_fixed (b v : 𝔽) (h₀ : ℝ) (S₀ : 𝕄) (t : ℝ) {y : 𝓑}
    (hm : ∀ i, y i ∈ sphericalHarmonic 5 2) :
    selfLCLow b v h₀ S₀ t y = selfLSPair (selfLSFixed b v h₀ S₀ t) (selfLSComponents y) := by
  rw [selfLCLow, self_ls_orthogonal _ _ hm]
  rfl

/-- The six rows in (6A.3), grouped by output. -/
theorem self_ls_six (h : ℝ) (S N : 𝕄) (U M H A : 𝔽) (c : ℝ) {y : 𝓑}
    (hm : ∀ i, y i ∈ sphericalHarmonic 5 2) :
    selfLDRows h S N U M H A c y =
      selfLSPair (selfLSRows h S N U M H A c) (selfLSComponents y) := by
  obtain ⟨L, hl⟩ := self_ls_line
  have hy (x : 𝔽) : selfLBY x y = ⟪L x, selfLBLower y⟫ := by rw [hl]; rfl
  rw [selfLDRows, self_ls_orthogonal S _ hm, self_ls_orthogonal N _ hm]
  dsimp only [selfLSComponents, selfLSPair, selfLSRows]
  simp only [hy, selfLBA, ← hl, map_sub, map_add, map_smul, inner_sub_left,
    inner_add_left, real_inner_smul_left, Pi.add_apply, Finset.sum_add_distrib, div_eq_mul_inv]
  ring

/-- The full varying source with its derivative placements unchanged. -/
theorem self_ls_source (b v : 𝔽) (h : ℝ) (S N : 𝕄) (h' : ℝ) (S' N' : 𝕄)
    (t : ℝ) {y : 𝓑} (hm : ∀ i, y i ∈ sphericalHarmonic 5 2) :
    selfLDSource b v h S N h' S' N' t y =
      selfLSPair (selfLSSource b v h S N h' S' N' t) (selfLSComponents y) := by
  dsimp only [selfLDSource, selfLDDeriv, selfLSSource]
  rw [self_ls_pair, self_ls_six _ _ _ _ _ _ _ _ hm, self_ls_six _ _ _ _ _ _ _ _ hm]

end HarmonicMap
