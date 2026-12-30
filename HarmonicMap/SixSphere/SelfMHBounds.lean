module

public import HarmonicMap.Defs.SelfMHBalance
public import HarmonicMap.SixSphere.SelfAngularSplitBudget
public import HarmonicMap.SixSphere.SelfMHVectors
public import HarmonicMap.SixSphere.SelfMHRatios
public import HarmonicMap.SixSphere.SelfMHChi
public import HarmonicMap.SixSphere.SelfMHBudget
import Mathlib.Tactic.Positivity

/-!
# Moment estimates for the actual frame

III.7A.1 of `main.tex`. Split the two vectors in the target frame.
The weak parts enter the same ratio, with no division by a moment.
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

/-- The two moment estimates imply all bounds needed for the fixed mean costs. -/
theorem self_mh_bounds (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (b m : 𝔼)
    {p l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10)
    (h₃ : (1.049 + 1.30 * l) * ((0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857)
      + 1.63 * l + 0.269 * p ^ 2 < 1)
    (h₄ : (0.15 * ‖b‖ ^ 2 + 6.5 * ‖m‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * l) :
    selfMHBounds f b m p l := by
  unfold selfMHBounds
  intro P y μ₀ R r v g j χ δ₁ a d C C₀
  obtain ⟨hR, hr, h, h', -⟩ := self_angular_split_budget f b m hl h₃ h₄
  obtain ⟨-, -, hb, hb', hj, hj'⟩ := self_mh_vectors (P b) (P m)
  obtain ⟨ht, ht', ht''⟩ := self_mh_ratios hl hl' (sq_nonneg p) hr h h'
  obtain ⟨hd, hχ, hχ'⟩ := self_mh_chi hl hl' (sq_nonneg p) hr hR hj ht
  have hg : 0 ≤ g := by unfold g; positivity
  exact ⟨hR, hr, hb, hb', hj, hj', h', ht, ht', ht'', hd, hχ, hχ',
    self_mh_budget hl (sq_nonneg p) hg hR ht' hχ'⟩

end HarmonicMap
